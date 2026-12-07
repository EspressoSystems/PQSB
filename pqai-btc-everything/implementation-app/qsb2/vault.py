"""qsb2.vault: a lock file as it is, or sealed with a passphrase.

A lock file holds the secrets of a vault: written with mode 600, never committed or shared. As written by `new`, it is
JSON in the clear, which is what every command has always read. With `--encrypt`, the same JSON is sealed: scrypt turns
the passphrase and a random salt into a 32-byte key, and ChaCha20-Poly1305 (RFC 8439) encrypts the JSON under it, with
the header itself as associated data. A sealed file is JSON too:

    {"vault": 1,
     "kdf": {"name": "scrypt", "n": 131072, "r": 8, "p": 1, "salt": "<32 hex>"},
     "aead": {"name": "chacha20poly1305", "nonce": "<24 hex>"},
     "ct": "<hex>", "tag": "<32 hex>"}

Any change to the file, in the header, the ciphertext or the tag, is refused: the header is authenticated with the
data, so a different salt, cost or nonce does not decrypt to something else, it fails the tag. A wrong passphrase
fails the same way, and the two are not told apart.

Plain Python and the standard library only: hashlib.scrypt is in it, and ChaCha20-Poly1305 is the 120 lines below,
checked against the RFC's own vectors in `tests/vault.py`. The passphrase is never taken from the command line, where
any process could read it, and never written anywhere.

What this protects: the file at rest, on a disk, in a backup, in a copy. During a search the solver's job file, which
holds the secrets it needs, exists in `<LOCK.json>.jobs` for the duration (qsb2/solver.py); this does not change that.
"""
import getpass
import hashlib
import hmac
import json
import os
import secrets
import struct
import sys

VAULT = 1
KDF_NAME = 'scrypt'
AEAD_NAME = 'chacha20poly1305'
KEY_BYTES, SALT_BYTES, NONCE_BYTES, TAG_BYTES = 32, 16, 12, 16

# The cost of a new file: 128 MiB, about 0.2 s on an Apple M5. A reader accepts a range around it, so a file made
# here opens on a slower machine, and a file naming a cost that would take minutes or gigabytes is refused.
N_DEFAULT, R_DEFAULT, P_DEFAULT = 1 << 17, 8, 1
N_MIN, N_MAX, R_MIN, R_MAX, P_MIN, P_MAX = 1 << 14, 1 << 18, 1, 16, 1, 4
MEMORY_MAX = 256 << 20

ENV = 'QSB2_PASSPHRASE'                          # for scripts, and for a process with no terminal
U32 = 0xffffffff
P1305 = (1 << 130) - 5
PAD16 = 16


class VaultError(ValueError):
    """The file is not one this version reads, or the passphrase it needs was not given."""


class Locked(VaultError):
    """The file is sealed, and the passphrase is wrong, or the file has been changed since it was sealed."""


# ---------------------------------------------------------------- ChaCha20, RFC 8439 section 2.3
def _rotl(v, c):
    return ((v << c) | (v >> (32 - c))) & U32


def _quarter(s, a, b, c, d):
    s[a] = (s[a] + s[b]) & U32; x = s[d] ^ s[a]; s[d] = _rotl(x, 16)
    s[c] = (s[c] + s[d]) & U32; x = s[b] ^ s[c]; s[b] = _rotl(x, 12)
    s[a] = (s[a] + s[b]) & U32; x = s[d] ^ s[a]; s[d] = _rotl(x, 8)
    s[c] = (s[c] + s[d]) & U32; x = s[b] ^ s[c]; s[b] = _rotl(x, 7)


def block(key, counter, nonce):
    """One 64-byte block: the key, the 32-bit block counter and the 12-byte nonce, in the state, 20 rounds."""
    if len(key) != KEY_BYTES or len(nonce) != NONCE_BYTES:
        raise ValueError('ChaCha20 takes a 32-byte key and a 12-byte nonce')
    state = [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574]
    state += list(struct.unpack('<8I', key)) + [counter & U32] + list(struct.unpack('<3I', nonce))
    work = list(state)
    for _ in range(10):
        _quarter(work, 0, 4, 8, 12); _quarter(work, 1, 5, 9, 13); _quarter(work, 2, 6, 10, 14); _quarter(work, 3, 7, 11, 15)
        _quarter(work, 0, 5, 10, 15); _quarter(work, 1, 6, 11, 12); _quarter(work, 2, 7, 8, 13); _quarter(work, 3, 4, 9, 14)
    return struct.pack('<16I', *[(a + b) & U32 for a, b in zip(work, state)])


def stream(key, counter, nonce, data):
    """data, XORed with the keystream that starts at the block counter."""
    out = bytearray(len(data))
    for at in range(0, len(data), 64):
        k = block(key, counter + at // 64, nonce)
        for i, byte in enumerate(data[at:at + 64]): out[at + i] = byte ^ k[i]
    return bytes(out)


# ---------------------------------------------------------------- Poly1305, RFC 8439 section 2.5
def tag(key, msg):
    """The 16-byte Poly1305 tag of msg under the 32-byte one-time key: r is clamped, s is added at the end."""
    if len(key) != 32: raise ValueError('Poly1305 takes a 32-byte one-time key')
    r = int.from_bytes(key[:16], 'little') & 0x0ffffffc0ffffffc0ffffffc0fffffff
    acc = 0
    for at in range(0, len(msg), 16):
        acc = (acc + int.from_bytes(msg[at:at + 16] + b'\x01', 'little')) * r % P1305
    return ((acc + int.from_bytes(key[16:], 'little')) & ((1 << 128) - 1)).to_bytes(16, 'little')


# ---------------------------------------------------------------- ChaCha20-Poly1305 AEAD, RFC 8439 section 2.8
def _pad(n):
    return b'' if n % PAD16 == 0 else bytes(PAD16 - n % PAD16)


def _mac_data(aad, ct):
    return aad + _pad(len(aad)) + ct + _pad(len(ct)) + struct.pack('<QQ', len(aad), len(ct))


def aead_seal(key, nonce, aad, plaintext):
    """(ciphertext, 16-byte tag) of plaintext under a 32-byte key and a 12-byte nonce, with aad authenticated."""
    if len(nonce) != NONCE_BYTES: raise ValueError('the AEAD takes a 12-byte nonce')
    otk = block(key, 0, nonce)[:32]
    ct = stream(key, 1, nonce, plaintext)
    return ct, tag(otk, _mac_data(aad, ct))


def aead_open(key, nonce, aad, ct, tag_in):
    """The plaintext, or Locked: the tag is checked, in constant time, before anything is returned."""
    if len(nonce) != NONCE_BYTES or len(tag_in) != TAG_BYTES: raise Locked('not a sealed lock file: its nonce or tag is the wrong length')
    otk = block(key, 0, nonce)[:32]
    if not hmac.compare_digest(tag(otk, _mac_data(aad, ct)), tag_in):
        raise Locked('the passphrase is wrong, or the file has been changed since it was sealed')
    return stream(key, 1, nonce, ct)


# ---------------------------------------------------------------- the key from the passphrase
def derive(passphrase, salt, n, r, p):
    """The 32-byte key scrypt gives from the passphrase, the salt and the cost."""
    phrase = passphrase.encode() if isinstance(passphrase, str) else passphrase
    if not phrase: raise VaultError('the passphrase is empty')
    return hashlib.scrypt(phrase, salt=salt, n=n, r=r, p=p, dklen=KEY_BYTES, maxmem=128 * r * (n + 2) + (8 << 20))


def header(kdf, aead):
    """The associated data: the header itself, canonically, so any change to it fails the tag."""
    return json.dumps({'vault': VAULT, 'kdf': kdf, 'aead': aead},
                      sort_keys=True, separators=(',', ':')).encode()


# ---------------------------------------------------------------- sealing a lock file
def is_sealed(d):
    return isinstance(d, dict) and d.get('vault') is not None


def _cost(kdf):
    """(n, r, p, salt) of a header, checked before scrypt runs: a file cannot ask for the machine's memory."""
    if not isinstance(kdf, dict) or kdf.get('name') != KDF_NAME:
        raise VaultError(f'not a sealed lock file this version reads: its kdf is not {KDF_NAME}')
    n, r, p = kdf.get('n'), kdf.get('r'), kdf.get('p')
    if not all(isinstance(x, int) and not isinstance(x, bool) for x in (n, r, p)):
        raise VaultError('not a sealed lock file: its kdf cost is not whole numbers')
    if not (N_MIN <= n <= N_MAX) or n & (n - 1) or not (R_MIN <= r <= R_MAX) or not (P_MIN <= p <= P_MAX):
        raise VaultError(f'not a sealed lock file this version reads: its cost is outside n {N_MIN} to {N_MAX}, '
                         f'r {R_MIN} to {R_MAX}, p {P_MIN} to {P_MAX}')
    if 128 * r * n > MEMORY_MAX:
        raise VaultError('not a sealed lock file this version reads: its cost asks for more than 256 MiB')
    try: salt = bytes.fromhex(kdf['salt'])
    except (KeyError, TypeError, ValueError): raise VaultError('not a sealed lock file: its salt is not hex') from None
    if len(salt) != SALT_BYTES: raise VaultError('not a sealed lock file: its salt is not 16 bytes')
    return n, r, p, salt


def seal(d, passphrase, n=N_DEFAULT, r=R_DEFAULT, p=P_DEFAULT):
    """The sealed header and ciphertext of a lock file's dict, as a dict to write as JSON."""
    if not 0 < n <= 0xffffffff or n & (n - 1): raise ValueError('n is a power of two, below 2^32')
    salt, nonce = secrets.token_bytes(SALT_BYTES), secrets.token_bytes(NONCE_BYTES)
    kdf = {'name': KDF_NAME, 'n': n, 'r': r, 'p': p, 'salt': salt.hex()}
    aead = {'name': AEAD_NAME, 'nonce': nonce.hex()}
    ct, mac = aead_seal(derive(passphrase, salt, n, r, p), nonce, header(kdf, aead),
                        json.dumps(d, indent=1).encode())
    return {'vault': VAULT, 'kdf': kdf, 'aead': aead, 'ct': ct.hex(), 'tag': mac.hex()}


def unseal(blob, passphrase):
    """The lock file's dict, or Locked: a wrong passphrase and a changed file fail the same way."""
    if not is_sealed(blob): return blob
    if blob.get('vault') != VAULT:
        raise VaultError(f'not a sealed lock file this version reads: it is version {blob.get("vault")!r}, and this reads 1')
    kdf, aead = blob.get('kdf'), blob.get('aead')
    n, r, p, salt = _cost(kdf)
    if not isinstance(aead, dict) or aead.get('name') != AEAD_NAME:
        raise VaultError(f'not a sealed lock file this version reads: its cipher is not {AEAD_NAME}')
    try: nonce = bytes.fromhex(aead['nonce'])
    except (KeyError, TypeError, ValueError): raise VaultError('not a sealed lock file: its nonce is not hex') from None
    try: ct, mac = bytes.fromhex(blob['ct']), bytes.fromhex(blob['tag'])
    except (KeyError, TypeError, ValueError): raise VaultError('not a sealed lock file: its ciphertext or tag is not hex') from None
    plain = aead_open(derive(passphrase, salt, n, r, p), nonce, header(kdf, aead), ct, mac)
    try: d = json.loads(plain)
    except ValueError: raise Locked('the file decrypts to something that is not JSON') from None
    if not isinstance(d, dict): raise Locked('the file decrypts to something that is not a lock file')
    return d


# ---------------------------------------------------------------- the file, and the passphrase
_OPEN = {}                                       # real path -> passphrase, for this process only


def passphrase_for(path):
    """The passphrase of a sealed file: the environment's, or asked for on a terminal, or a refusal. Never argv."""
    phrase = os.environ.get(ENV)
    if phrase: return phrase
    if not sys.stdin.isatty():
        raise Locked(f'{os.path.basename(path)} is sealed, and no passphrase was given: set {ENV}, or run this on a '
                     'terminal to be asked for it')
    phrase = getpass.getpass(f'passphrase for {os.path.basename(path)}: ')
    if not phrase: raise Locked('the passphrase is empty')
    return phrase


def passphrase_new(path):
    """A passphrase for a file about to be sealed: asked for twice, so a typo cannot lock the secrets away."""
    phrase = os.environ.get(ENV)
    if phrase: return phrase
    if not sys.stdin.isatty():
        raise Locked(f'--encrypt needs a passphrase, and there is no terminal to ask for one: set {ENV}')
    phrase = getpass.getpass(f'passphrase for the new {os.path.basename(path)}: ')
    if not phrase: raise Locked('the passphrase is empty')
    if getpass.getpass('again: ') != phrase: raise Locked('the two passphrases differ')
    return phrase


def remember(path, phrase):
    """Keep the passphrase for this file, for this process: the spend rewrites the file it read."""
    _OPEN[os.path.realpath(path)] = phrase


def forget(path=None):
    _OPEN.clear() if path is None else _OPEN.pop(os.path.realpath(path), None)


def read(path, passphrase=None):
    """A lock file's dict, sealed or not. The passphrase is kept for the write that follows a spend."""
    with open(path) as f: d = json.load(f)
    if not is_sealed(d): return d
    phrase = passphrase or _OPEN.get(os.path.realpath(path)) or passphrase_for(path)
    d = unseal(d, phrase)
    remember(path, phrase)
    return d


def sealed_for_write(path, d):
    """d, sealed when this file was sealed: the passphrase the read kept, or the one --encrypt registered."""
    phrase = _OPEN.get(os.path.realpath(path))
    if phrase is None or is_sealed(d): return d
    return seal(d, phrase)
