# The sealed lock file

`lock.json` holds a vault's secrets. `p2wsh new` and `legacy new` write it as JSON in the clear, mode 600. With
`--encrypt`, the same JSON is sealed under a passphrase, and every command that reads the file asks for it:

```sh
python3 -m qsb2 p2wsh new lock.json --level 80 --encrypt
python3 -m qsb2 p2wsh spend lock.json --outpoint TXID:VOUT --amount SATS --to ADDRESS --satvb 2 --funding fund.hex
```

The passphrase is asked for twice when the file is made, so a typo cannot lock the secrets away, and once for each
command after. It is never taken from the command line, where other processes could read it, and never written
anywhere. `QSB2_PASSPHRASE` in the environment is used instead of the terminal, for scripts.

**There is no recovery.** A sealed file whose passphrase is lost cannot be opened, by us or by anyone.

## The file

A plaintext lock file is what it always was. A sealed one is JSON too:

```json
{"vault": 1,
 "kdf": {"name": "scrypt", "n": 131072, "r": 8, "p": 1, "salt": "<32 hex characters>"},
 "aead": {"name": "chacha20poly1305", "nonce": "<24 hex characters>"},
 "ct": "<the lock's JSON, encrypted>",
 "tag": "<32 hex characters>"}
```

- **Key.** scrypt (`hashlib.scrypt`, in the standard library) over the passphrase and the 16-byte salt, to 32 bytes.
  A new file uses n = 2^17, r = 8, p = 1: 128 MiB, about 0.2 s on an Apple M5. A reader accepts n from 2^14 to 2^18,
  a power of two, r from 1 to 16, p from 1 to 4, and at most 256 MiB in all. The cost is checked before scrypt runs,
  so a file cannot ask this machine for a gigabyte.
- **Cipher.** ChaCha20-Poly1305 as RFC 8439 defines it, with a fresh random 12-byte nonce. `tests/vault.py` checks the
  implementation against the RFC's own vectors: the block function (2.6.2), ChaCha20 (2.4.2), Poly1305 (2.5.2) and
  the AEAD (2.8.2), ciphertext and tag byte for byte.
- **What is authenticated.** The header itself is the associated data, canonically written:
  `{"aead":{...},"kdf":{...},"vault":1}` with sorted keys and no spaces. So changing the salt, the cost, the nonce or
  a name does not decrypt to something else: it fails the tag. A wrong passphrase fails the same way, and the two are
  not told apart.
- **Writes.** A spend records itself in the file, so the file is rewritten: under a fresh salt and nonce, with the
  same passphrase, which the process kept for that one file.

Reading one outside the commands:

```python
import json
from qsb2 import vault

sealed = json.load(open('lock.json'))
print(vault.unseal(sealed, 'the passphrase'))          # the lock's dict, or vault.Locked
```

`qsb2/vault.py` is 250 lines of plain Python with no dependency: it is meant to be read, not trusted.

## What it protects, and what it does not

It protects the file at rest: on a disk, in a backup, in a copy, in a folder that leaks. A copy taken before the
spend does not open the vault: the file it holds still needs the passphrase, and the spend is recorded inside the
sealed file as well.

It does not protect the secrets while a command is running. During a search, the solver's job file holds the secrets
it needs, in `LOCK.json.jobs` (mode 700), for the length of the search (`qsb2/solver.py`), and the process holds the
passphrase in memory. The page, `tools/pqsb_app.py`, does not ask for a passphrase: it reads a sealed lock only when
`QSB2_PASSPHRASE` is in its environment.
