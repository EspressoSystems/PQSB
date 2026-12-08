"""Bitcoin Core's consensus library, through verifier/, and a regtest node."""
import base64
import json
import os
import shutil
import subprocess
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VERIFIER = os.path.join(ROOT, 'verifier', 'target', 'release', 'qsb_verify' + ('.exe' if os.name == 'nt' else ''))   # cargo adds .exe on Windows


def consensus(spend_hex, funding_hex, vout, index=0):
    """True if libbitcoinconsensus accepts input `index` with every consensus rule before Taproot, False if not, None
    if verifier/ is not built (cargo build --release in verifier/). No relay rule is applied."""
    if not os.path.exists(VERIFIER): return None
    from .tx import parse_tx
    value, spk = parse_tx(bytes.fromhex(funding_hex)).outputs[vout]
    return consensus_output(spend_hex, spk, value, index)


def consensus_output(spend_hex, spk, value, index=0):
    """consensus() for an output given by its script and amount, without the transaction that made it."""
    if not os.path.exists(VERIFIER): return None
    line = f'{spk.hex()} {value} {spend_hex} {index}\n'
    out = subprocess.run([VERIFIER], input=line, capture_output=True, text=True, check=True).stdout.strip()
    if out not in ('0', '1'): raise RuntimeError('unexpected verifier output')
    return out == '1'


def require_verifier():
    """Exercise the native library on both a passing and a failing script before committing a mainnet vault."""
    from hashlib import sha256
    from .tx import Tx, Input
    probe = Tx()
    probe.inputs.append(Input('11' * 32, 0))
    probe.outputs.append((1, b'\x51'))
    # A P2WSH output committing to OP_TRUE accepts that witness script and rejects a different one.
    spk = (b'\x00\x20' + sha256(b'\x51').digest()).hex()
    probe.inputs[0].witness = [b'\x51']
    valid = probe.serialize().hex()
    probe.inputs[0].witness = [b'\x00']
    inputs = f'{spk} 2 {valid} 0\n{spk} 2 {probe.serialize().hex()} 0\n'
    try:
        result = subprocess.run([VERIFIER], input=inputs, capture_output=True, text=True, timeout=5, check=True)
        if result.stdout.splitlines() == ['1', '0']:
            return
    except (OSError, subprocess.SubprocessError, UnicodeError):
        pass
    raise ValueError('Mainnet requires a working consensus verifier. Build it in verifier/ with cargo build --release '
                     'and check its runtime libraries.')


def binary_in(directory, name):
    """Resolve a native tool in the selected directory, including Windows .exe builds."""
    if directory:
        for filename in ((name + '.exe', name) if os.name == 'nt' else (name,)):
            path = os.path.join(directory, filename)
            if os.path.isfile(path) and os.access(path, os.X_OK):
                return path
    return None


def bitcoind():
    configured = binary_in(os.environ.get('BITCOIN_BIN'), 'bitcoind')
    if configured: return configured
    path = shutil.which('bitcoind')
    if not path: raise SystemExit('bitcoind not found: set BITCOIN_BIN to the directory that holds it')
    return path


class Node:
    """A throwaway regtest node with a wallet, funded by default."""

    def __init__(self, port=18765, extra=(), *, initial_blocks=110):
        self.dir = tempfile.mkdtemp(prefix='qsb2-regtest-')
        self.port = port
        self.proc = subprocess.Popen([bitcoind(), '-regtest', f'-datadir={self.dir}', f'-rpcport={port}', '-listen=0',
                                      '-server=1', '-fallbackfee=0.0002', '-printtoconsole=0', *extra],
                                     stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        cookie = os.path.join(self.dir, 'regtest', '.cookie')
        self.wallet = None
        for _ in range(240):
            if os.path.exists(cookie):
                try:
                    self.auth = base64.b64encode(open(cookie, 'rb').read()).decode()
                    self.call('getblockcount'); break
                except Exception:
                    pass
            time.sleep(0.25)
        else:
            self.stop(); raise SystemExit('bitcoind did not start')
        self.call('createwallet', 'w'); self.wallet = 'w'
        self.addr = self.call('getnewaddress')
        if initial_blocks:
            self.call('generatetoaddress', initial_blocks, self.addr)

    def call(self, method, *params):
        import http.client                           # here, not at the top: only a node needs it, and it takes 17 ms to load
        c = http.client.HTTPConnection('127.0.0.1', self.port, timeout=600)
        c.request('POST', f'/wallet/{self.wallet}' if self.wallet else '/',
                  json.dumps({'method': method, 'params': list(params), 'id': 1}),
                  {'Authorization': 'Basic ' + self.auth, 'Content-Type': 'application/json'})
        r = json.loads(c.getresponse().read())
        if r.get('error'): raise RuntimeError(f"{method}: {r['error']['message']}")
        return r['result']

    def spk(self, addr):
        return bytes.fromhex(self.call('getaddressinfo', addr)['scriptPubKey'])

    def stop(self):
        try: self.call('stop')
        except Exception: pass
        try: self.proc.wait(timeout=30)
        except Exception: self.proc.kill()
        shutil.rmtree(self.dir, ignore_errors=True)


def verdict(r):
    return 'accepted' if r['allowed'] else 'refused, ' + r.get('reject-reason', '?')
