"""A single-output SegWit PQSB spend and a recipient-funded fee bump on regtest."""
import argparse
from decimal import Decimal
import json
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from qsb2 import check, p2wsh_pins
from qsb2.tx import p2wsh_address

FLOOR = 6  # sat/vB


def pqsb(*args):
    subprocess.run([sys.executable, '-m', 'qsb2', 'p2wsh', *map(str, args)],
                   cwd=ROOT, check=True)


def template_ids(node):
    template = node.call('getblocktemplate', {'rules': ['segwit']})
    return {entry['txid'] for entry in template['transactions']}


def package_rate(node, child):
    entry = node.call('getmempoolentry', child)
    assert entry['ancestorcount'] == 2
    fee = Decimal(str(entry['fees']['ancestor'])) * 100_000_000
    return fee / entry['ancestorsize']


def run(node, folder, level):
    check.require_verifier()
    lock = folder / 'lock.json'
    pqsb('new', lock, '--level', level, '--network', 'regtest')
    vault = p2wsh_address('regtest', p2wsh_pins.from_json(json.loads(lock.read_text())).script)
    funding = node.call('send', [{vault: 0.001}], None, 'unset', 20)['txid']
    node.call('generatetoaddress', 1, node.addr)
    funding_hex = node.call('gettransaction', funding)['hex']
    funding_path = folder / 'fund.hex'
    funding_path.write_text(funding_hex)
    outputs = node.call('decoderawtransaction', funding_hex)['vout']
    vout, = [v['n'] for v in outputs if v['scriptPubKey'].get('address') == vault]

    node.call('createwallet', 'recipient')
    node.wallet = 'recipient'
    destination = node.call('getnewaddress', '', 'bech32')
    pqsb('spend', lock, '--outpoint', f'{funding}:{vout}', '--amount', 100000,
         '--to', destination, '--fee', 2120, '--funding', funding_path)
    parent_raw = lock.with_suffix('.spend.hex').read_text().strip()
    parent = node.call('sendrawtransaction', parent_raw)
    decoded = node.call('decoderawtransaction', parent_raw)
    output, = decoded['vout']
    assert output['scriptPubKey']['address'] == destination
    assert node.call('getmempoolentry', parent)['wtxid'] == decoded['hash']

    # An ordinary recipient key controls output 0. Leave wallet change that
    # bumpfee can reduce. The recipient wallet has no other coins.
    first = node.call('send', [{node.call('getnewaddress'): 0.0004}], None, 'unset', 3,
                      {'inputs': [{'txid': parent, 'vout': 0}], 'add_inputs': False,
                       'replaceable': True})['txid']
    before = package_rate(node, first)
    assert before < FLOOR, f'initial package is not below the mining floor: {before}'
    assert not {parent, first} & template_ids(node), 'below-floor package selected for mining'

    replacement = node.call('bumpfee', first, {'fee_rate': 12})['txid']
    after = package_rate(node, replacement)
    assert after > FLOOR, f'replacement package is not above the mining floor: {after}'
    assert first not in node.call('getrawmempool'), 'original child was not evicted'
    assert node.call('getrawtransaction', parent) == parent_raw
    vin, = node.call('getrawtransaction', replacement, True)['vin']
    assert (vin['txid'], vin['vout']) == (parent, 0)

    # Core briefly caches its block template after mempool updates.
    deadline = time.monotonic() + 30
    while not {parent, replacement} <= template_ids(node):
        if time.monotonic() >= deadline:
            raise RuntimeError('replacement package missing from block template')
        time.sleep(0.25)
    block, = node.call('generatetoaddress', 1, node.addr)
    mined = node.call('getblock', block)['tx']
    assert parent in mined and replacement in mined and first not in mined
    assert node.call('getrawtransaction', parent, False, block) == parent_raw
    version = node.call('getnetworkinfo')['subversion']
    print(f'{version} level {level}, package {before:.2f} -> {after:.2f} sat/vB, '
          f'mining floor {FLOOR} sat/vB; mined original parent {parent} and child {replacement}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--level', type=int, choices=[64, 80], default=64)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        with socket.socket() as port:
            port.bind(('127.0.0.1', 0))
            rpc_port = port.getsockname()[1]
        mining_floor = Decimal(FLOOR) / 100_000  # sat/vB to BTC/kvB
        node = check.Node(port=rpc_port, extra=['-acceptnonstdtxn=0', f'-blockmintxfee={mining_floor:.8f}'])
        try:
            run(node, Path(directory), args.level)
        finally:
            node.stop()
