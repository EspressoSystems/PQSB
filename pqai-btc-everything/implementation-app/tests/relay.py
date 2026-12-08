"""Relay a fresh level-64 SegWit spend to a second regtest node before mining it.

Run python3 tests/relay.py with BITCOIN_BIN set and solver/ and verifier/ built.
"""
import os
import socket
import sys
import time
from contextlib import ExitStack, closing

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from qsb2 import check, cli, p2wsh_pins, solver
from qsb2.tx import p2wsh_address, script_of_address


def wait_for(predicate, description):
    deadline = time.monotonic() + 60
    while time.monotonic() < deadline:
        if predicate():
            return
        time.sleep(0.1)
    raise TimeoutError(description)


def relay():
    if not os.path.isfile(check.VERIFIER) or not solver.default_solver():
        raise SystemExit('build solver/ and verifier/ first')
    with ExitStack() as nodes:
        # Allocate distinct loopback ports without assuming other tests are idle.
        with ExitStack() as sockets:
            ports = []
            for _ in range(3):
                sock = sockets.enter_context(closing(socket.socket()))
                sock.bind(('127.0.0.1', 0))
                ports.append(sock.getsockname()[1])
        sender_rpc, receiver_rpc, receiver_p2p = ports
        endpoint = f'127.0.0.1:{receiver_p2p}'
        receiver_flags = ('-listen=1', f'-bind={endpoint}', f'-port={receiver_p2p}',
                          '-listenonion=0', '-connect=0', '-acceptnonstdtxn=0')
        receiver = check.Node(receiver_rpc, receiver_flags, initial_blocks=0)
        nodes.callback(receiver.stop)
        sender = check.Node(sender_rpc, (f'-connect={endpoint}', '-acceptnonstdtxn=0'))
        nodes.callback(sender.stop)

        lock = p2wsh_pins.PinLock.level(64)
        addr = p2wsh_address('regtest', lock.script)
        fid = sender.call('sendtoaddress', addr, 0.001)
        tip = sender.call('generatetoaddress', 1, sender.addr)[0]
        wait_for(lambda: receiver.call('getbestblockhash') == tip, 'peer did not receive the funding block')
        funding = sender.call('gettransaction', fid)['hex']
        _, vout, amount = cli.parse_funding(bytes.fromhex(funding), script_of_address(addr, 'regtest'))
        fee = 2 * lock.spend_vsize(script_of_address(receiver.addr, 'regtest'))
        tx = cli.p2wsh_build_spend(lock, 'regtest', f'{fid}:{vout}', amount, receiver.addr, fee)
        raw, txid = tx.serialize().hex(), tx.txid()
        if check.consensus(raw, funding, vout) is not True:
            raise RuntimeError('local consensus check failed')
        sender.call('sendrawtransaction', raw)
        wait_for(lambda: txid in receiver.call('getrawmempool'), 'spend did not reach the peer mempool')
        if receiver.call('getmempoolentry', txid)['wtxid'] != sender.call('getmempoolentry', txid)['wtxid']:
            raise RuntimeError('peers received different witnesses')
        block = receiver.call('generatetoaddress', 1, receiver.addr)[0]
        wait_for(lambda: sender.call('getbestblockhash') == block, 'sender did not receive the peer block')
        if txid not in sender.call('getblock', block, 1)['tx']:
            raise RuntimeError('peer block omitted the spend')
        print(f'level 64: relayed before mining; spend {txid}, peer block {block}')


if __name__ == '__main__':
    relay()
