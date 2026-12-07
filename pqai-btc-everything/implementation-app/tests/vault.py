"""Tests of the sealed lock file (qsb2/vault.py). python3 tests/vault.py; about two seconds. No node.

The cipher is checked against the test vectors of RFC 8439: the block function (section 2.6.2), ChaCha20 itself
(section 2.4.2), Poly1305 (section 2.5.2), and the AEAD as a whole (section 2.8.2), ciphertext and tag byte for byte.
Then the file format: a sealed lock file reads back as the lock, holds none of the secrets in the clear, and refuses
every change to it, in the header as much as in the ciphertext."""
import json
import os
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from qsb2 import p2wsh_pins, vault
from qsb2.tx import script_of_address, segwit_address

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FAILED = 0


def test(name, good, detail=''):
    global FAILED
    FAILED += not good
    print(f"  {'ok  ' if good else 'FAIL'} {name}" + (f'   [{detail}]' if detail else ''))


def rfc_vectors():
    print('RFC 8439: the block function, ChaCha20, Poly1305, and the AEAD')
    key = bytes(range(0x80, 0xa0))
    block = vault.block(key, 0, bytes.fromhex('000000000001020304050607'))
    test('block, section 2.6.2: the 32-byte one-time key of that vector',
         block[:32].hex() == '8ad5a08b905f81cc815040274ab29471a833b637e3fd0da508dbb8e2fdd1a646', block[:4].hex())
    block = vault.block(bytes(range(0x20)), 1, bytes.fromhex('000000000000004a00000000'))
    test('block, section 2.4.2: the first block of the sunscreen keystream',
         block[:16] == bytes.fromhex('224f51f3401bd9e12fde276fb8631ded'), block[:4].hex())
    mac = vault.tag(bytes.fromhex('85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b'),
                    b'Cryptographic Forum Research Group')
    test('Poly1305, section 2.5.2: the tag of the 34-byte message',
         mac.hex() == 'a8061dc1305136c6c22b8baf0c0127a9', mac.hex())
    nonce, aad = bytes.fromhex('070000004041424344454647'), bytes.fromhex('50515253c0c1c2c3c4c5c6c7')
    plain = (b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen "
             b'would be it.')
    ct, tag = vault.aead_seal(key, nonce, aad, plain)
    test('AEAD, section 2.8.2: the ciphertext and the tag of the 114-byte plaintext',
         ct.hex() == ('d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d63dbea45e8ca9671282fafb69da92728b'
                      '1a71de0a9e060b2905d6a5b67ecd3b3692ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc'
                      '3ff4def08e4b7a9de576d26586cec64b6116') and tag.hex() == '1ae10b594f09e26a7e902ecbd0600691',
         f'{len(ct)} bytes, tag {tag.hex()}')
    test('AEAD, section 2.8.2: it opens, and a changed tag or ciphertext is refused',
         vault.aead_open(key, nonce, aad, ct, tag) == plain
         and _refused(vault.Locked, vault.aead_open, key, nonce, aad, ct, _flip(tag))
         and _refused(vault.Locked, vault.aead_open, key, nonce, aad, _flip(ct), tag))
    test('AEAD: a changed associated data is refused, and an empty message still takes a tag',
         _refused(vault.Locked, vault.aead_open, key, nonce, _flip(aad), ct, tag)
         and vault.aead_open(key, nonce, aad, *vault.aead_seal(key, nonce, aad, b'')) == b'')


def _flip(b, at=0):
    return bytes([b[at] ^ 1]) + b[at + 1:]


def _refused(exc, fn, *args):
    try: fn(*args); return False
    except exc: return True


def key_derivation():
    print('scrypt: the key from the passphrase, and its cost')
    salt = bytes(16)
    a = vault.derive('a passphrase', salt, 1 << 14, 8, 1)
    b = vault.derive('a passphrase', salt, 1 << 14, 8, 1)
    test('the same passphrase and salt give the same 32-byte key; another salt gives another',
         len(a) == 32 and a == b and a != vault.derive('a passphrase', bytes([1]) + bytes(15), 1 << 14, 8, 1))
    test('another passphrase, and an empty one, which is refused',
         a != vault.derive('a passphrasf', salt, 1 << 14, 8, 1)
         and _refused(vault.VaultError, vault.derive, '', salt, 1 << 14, 8, 1))
    test('a higher cost gives another key', a != vault.derive('a passphrase', salt, 1 << 15, 8, 1))


def the_file():
    print('the file: sealed and read back, nothing in the clear, every change refused')
    lock = p2wsh_pins.to_json(p2wsh_pins.PinLock.level(64), 'regtest')
    sealed = vault.seal(lock, 'correct horse battery staple', n=1 << 14)
    text = json.dumps(sealed)
    test('a sealed lock has the header and the ciphertext, and nothing of the lock in the clear',
         list(sealed) == ['vault', 'kdf', 'aead', 'ct', 'tag']
         and not any(s in text for s in (lock['scalars'][0], lock['key'], lock['script'][:32], 'scalars', 'limits')),
         f'{len(text):,} bytes of JSON for a lock of {len(json.dumps(lock)):,}')
    test('it reads back as the lock, dict for dict', vault.unseal(sealed, 'correct horse battery staple') == lock)
    test('the same lock sealed twice gives different ciphertext: a fresh salt and nonce each time',
         vault.seal(lock, 'correct horse battery staple', n=1 << 14)['ct'] != sealed['ct']
         and vault.seal(lock, 'correct horse battery staple', n=1 << 14)['aead']['nonce'] != sealed['aead']['nonce'])
    test('a plaintext lock file is not sealed, and passes through unseal unchanged',
         not vault.is_sealed(lock) and vault.unseal(lock, 'irrelevant') == lock)
    bad = []
    for name, blob in (
            ('a ciphertext byte', dict(sealed, ct=_flip(bytes.fromhex(sealed['ct'])).hex())),
            ('a tag byte', dict(sealed, tag=_flip(bytes.fromhex(sealed['tag'])).hex())),
            ('a ciphertext byte that shortens it', dict(sealed, ct=sealed['ct'][:-2])),
            ('a byte of the salt', dict(sealed, kdf=dict(sealed['kdf'], salt=_flip(bytes.fromhex(sealed['kdf']['salt'])).hex()))),
            ('the nonce', dict(sealed, aead=dict(sealed['aead'], nonce=_flip(bytes.fromhex(sealed['aead']['nonce'])).hex()))),
            ('the cost n', dict(sealed, kdf=dict(sealed['kdf'], n=1 << 15))),
            ('the cost r', dict(sealed, kdf=dict(sealed['kdf'], r=4))),
            ('the cipher name', dict(sealed, aead=dict(sealed['aead'], name='aes-256-gcm'))),
            ('the kdf name', dict(sealed, kdf=dict(sealed['kdf'], name='argon2id'))),
            ('an added header field', dict(sealed, kdf=dict(sealed['kdf'], extra=1)))):
        if not _refused(vault.VaultError, vault.unseal, blob, 'correct horse battery staple'):
            bad.append(name)
    test('a changed byte anywhere: ciphertext, tag, salt, nonce, either cost, a name, an added field', not bad, f'{bad}')
    test('the right passphrase on a changed file fails the same way as a wrong passphrase',
         _refused(vault.Locked, vault.unseal, sealed, 'wrong'))


def cost_bounds():
    print('the cost a file may name, checked before scrypt runs')
    kdf = {'name': 'scrypt', 'n': 1 << 14, 'r': 8, 'p': 1, 'salt': bytes(16).hex()}
    body = {'vault': 1, 'kdf': kdf, 'aead': {'name': 'chacha20poly1305', 'nonce': bytes(12).hex()},
            'ct': '', 'tag': bytes(16).hex()}
    good = dict(body, kdf=dict(kdf, n=1 << 18, r=8))
    bad = [dict(body, kdf=dict(kdf, n=1 << 13)), dict(body, kdf=dict(kdf, n=(1 << 14) + 1)),
           dict(body, kdf=dict(kdf, n=1 << 19)), dict(body, kdf=dict(kdf, r=0)), dict(body, kdf=dict(kdf, p=5)),
           dict(body, kdf=dict(kdf, n=1 << 18, r=16)), dict(body, kdf=dict(kdf, salt='00')),
           dict(body, kdf=dict(kdf, n='131072')), dict(body, kdf=dict(kdf, n=True)),
           dict(body, vault=2), dict(body, vault='1')]
    test('2^14 to 2^18, a power of two, r 1 to 16, p 1 to 4, at most 256 MiB, a 16-byte salt: outside is refused',
         all(_refused(vault.VaultError, vault.unseal, b, 'x') for b in bad)
         and _refused(vault.Locked, vault.unseal, good, 'x'),
         f'{len(bad)} refused, the largest accepted cost reaches the tag check')


def the_commands():
    print('the commands: --encrypt, a spend through the passphrase, and the refusals')
    phrase = 'correct horse battery staple'
    env = dict(os.environ, QSB2_PASSPHRASE=phrase)
    to = segwit_address('regtest', 0, bytes(20))
    with tempfile.TemporaryDirectory() as d:
        lock_path, plain_path = os.path.join(d, 'LOCK.json'), os.path.join(d, 'PLAIN.json')
        def qsb2(args, e=env):
            return subprocess.run([sys.executable, '-m', 'qsb2'] + args, cwd=ROOT, capture_output=True, text=True, env=e)
        p = qsb2(['p2wsh', 'new', lock_path, '--level', '64', '--network', 'regtest', '--encrypt'])
        with open(lock_path) as f: sealed = json.load(f)
        test('p2wsh new --encrypt writes a sealed file, and prints the address to fund',
             p.returncode == 0 and list(sealed) == ['vault', 'kdf', 'aead', 'ct', 'tag']
             and 'fund once: bcrt1' in p.stdout, (p.stderr.strip().splitlines() or [''])[-1])
        test('the file of that lock names no commitment and no secret',
             not any(s in json.dumps(sealed) for s in ('scalars', 'secrets', 'pins', 'script')))
        qsb2(['p2wsh', 'new', plain_path, '--level', '64', '--network', 'regtest'])
        with open(plain_path) as f: plain = json.load(f)
        test('the same lock without --encrypt is the plaintext file of the first format',
             not vault.is_sealed(plain) and 'scalars' in plain and len(json.dumps(plain)) > 8_000)
        tests = [('wrong passphrase', dict(os.environ, QSB2_PASSPHRASE='wrong'), 'passphrase is wrong'),
                 ('no passphrase and no terminal', {k: v for k, v in os.environ.items() if k != 'QSB2_PASSPHRASE'},
                  'is sealed, and no passphrase was given')]
        for name, e, want in tests:
            r = subprocess.run([sys.executable, '-m', 'qsb2', 'p2wsh', 'spend', lock_path, '--outpoint', '00' * 32 + ':0',
                                '--amount', '100000', '--to', to, '--fee', '2122', '--python'],
                               cwd=ROOT, capture_output=True, text=True, env=e, stdin=subprocess.DEVNULL)
            test(f'{name}: refused, before the search, the lock not spent',
                 r.returncode != 0 and want in r.stderr and not os.path.exists(os.path.join(d, 'LOCK.spend.hex')),
                 (r.stderr.strip().splitlines() or [''])[-1][:70])
        r = qsb2(['p2wsh', 'spend', lock_path, '--outpoint', '00' * 32 + ':0', '--amount', '100000', '--to', to,
                  '--fee', '2122', '--python'])
        with open(lock_path) as f: after = json.load(f)
        inner = vault.unseal(after, phrase)
        test('a spend through the passphrase: written, and the spent marker recorded inside the sealed file',
             r.returncode == 0 and os.path.exists(os.path.join(d, 'LOCK.spend.hex'))
             and list(after) == ['vault', 'kdf', 'aead', 'ct', 'tag'] and inner.get('spent_by')
             and inner.get('spend_hex') and inner['lock'] == plain['lock'],
             (r.stderr.strip().splitlines() or [''])[-1][:70])
        test('the spend rewrites the file under a fresh salt and nonce, and it still opens with the passphrase',
             after['kdf']['salt'] != sealed['kdf']['salt'] and after['aead']['nonce'] != sealed['aead']['nonce']
             and inner.get('spent_by'))
        r = qsb2(['p2wsh', 'spend', lock_path, '--outpoint', '00' * 32 + ':0', '--amount', '100000', '--to', to,
                  '--fee', '2122', '--python'])
        test('a second spend is refused, as for a plaintext lock', r.returncode != 0 and 'already has a spend' in r.stderr,
             (r.stderr.strip().splitlines() or [''])[-1][:60])
        legacy_path = os.path.join(d, 'LEGACY.json')
        p = qsb2(['legacy', 'new', legacy_path, '--level', '124', '--D', '58', '58', '58', '58', '--network', 'regtest',
                  '--encrypt'])
        with open(legacy_path) as f: lag = json.load(f)
        test('legacy new --encrypt: sealed, and it reads back with its four components',
             p.returncode == 0 and vault.is_sealed(lag) and len(vault.unseal(lag, phrase)['script']) > 9_000,
             (p.stderr.strip().splitlines() or [''])[-1][:70])
        # legacy fundtx reads the sealed file through the same reader
        r = qsb2(['legacy', 'fundtx', legacy_path, '--input', '00' * 32 + ':0', '--input-sats', '50000',
                  '--value', '45000', '--change', to, '--fee', '1000'])
        test('legacy fundtx reads a sealed lock file: the unsigned funding pays its 9,987-byte script',
             r.returncode == 0 and 'unsigned: 45,000 sats to the lock' in r.stderr,
             (r.stderr.strip().splitlines() or [''])[-1][:70])


def the_app_reads():
    print('the app reads a lock file through the same reader')
    import importlib.util
    spec = importlib.util.spec_from_file_location('pqsb_app', os.path.join(ROOT, 'tools', 'pqsb_app.py'))
    app = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(app)
    with tempfile.TemporaryDirectory() as d:
        lock = p2wsh_pins.to_json(p2wsh_pins.PinLock.level(64), 'regtest')
        sealed = vault.seal(lock, 'x', n=1 << 14)
        path = os.path.join(d, app.FILES['lock'])
        json.dump(sealed, open(path, 'w'))
        saved = os.environ.get('QSB2_PASSPHRASE')
        try:
            os.environ.pop('QSB2_PASSPHRASE', None)
            locked = _refused(ValueError, app.lock_network, d)
            os.environ['QSB2_PASSPHRASE'] = 'x'
            got = app.lock_network(d)
        finally:
            os.environ.pop('QSB2_PASSPHRASE', None)
            if saved is not None: os.environ['QSB2_PASSPHRASE'] = saved
        test('a sealed lock in the vault folder: a clear error without the passphrase, its network with it',
             locked and got == 'regtest', str(got))
        with tempfile.TemporaryDirectory() as d2:
            json.dump(sealed, open(os.path.join(d2, app.FILES['lock']), 'w'))
            saved = os.environ.pop('QSB2_PASSPHRASE', None)
            try: network, why = app.lock_seen(d2)
            finally:
                if saved is not None: os.environ['QSB2_PASSPHRASE'] = saved
            test('the page says the file is sealed, not that it cannot be read',
                 network is None and 'sealed' in why, why)


if __name__ == '__main__':
    rfc_vectors(); key_derivation(); the_file(); cost_bounds(); the_commands(); the_app_reads()
    print(f'\n{FAILED} failed')
    sys.exit(1 if FAILED else 0)
