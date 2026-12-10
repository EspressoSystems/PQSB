"""Tests of the explorer's scanner (qsb2/scan.py). python3 tests/scan.py; with BITCOIN_BIN set, also end to end on regtest.

1. The mainnet transactions in mainnet/ and ../implementation-main/mainnet/, classified and checked from their hex; each
   spend with one satoshi less paid is refused.
2. The same transactions at their real heights in a chain served by a stand-in for the node's RPC: a scan from 978,243
   finds each, links fundings and spends, lists a funded Legacy lock that is unspent, ignores ordinary transactions,
   rescans idempotently, and follows a reorg.
3. The same transactions in a chain of real raw blocks served by two stand-ins for Esplora APIs (--source esplora):
   the scan finds and checks each; a block, a witness or a spent transaction that a source changed is refused (the
   other source's is used, or the scan stops), and so are sources that keep differing on a block's hash.
   The lock with tags over groups: every level's script classifies as its layout and level; a spend of each of the three
   layouts at test lengths (a test lock, found by Python, on a made-up funding) passes every check, and is refused with
   one satoshi less, with two tags exchanged, and with a witness that leaves more arrangements than the layout's cap.
4. On regtest (BITCOIN_BIN): a SegWit lock with tags and one with pins at level 64's real lengths and a Legacy lock at
   D = 58, funded and spent on a node, then scanned over RPC; then a reorg of the block with the SegWit spend with pins.
"""
import re
import ast
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from decimal import Decimal

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
from qsb2 import check, esplora, legacy_four, p2wsh_pins, p2wsh_tags, scan
from qsb2.script import sha256d
from qsb2.tx import varint
from qsb2.script import push, num, OP_CHECKMULTISIG
from qsb2.tx import Tx, Input, parse_tx

FAILED, SKIPPED = [], []
MAIN = os.path.join(ROOT, 'mainnet')
OLD = os.path.join(ROOT, '..', 'implementation-main', 'mainnet')
LIBRARY = os.path.exists(check.VERIFIER)


def test(name, good, detail=''):
    if not good: FAILED.append(name)
    print(f"  {'ok  ' if good else 'FAIL'} {name}" + (f'   [{detail}]' if detail else ''))


def skip(name, why):
    SKIPPED.append(name); print(f'  skip {name}   [{why}]')


def hexof(folder, name):
    return open(os.path.join(folder, name)).read().strip()


# The acceptance set: (folder, funding file, spend file, funding height, spend height, layout, level, miner tag)
KNOWN = [
    (MAIN, 'p2wsh-funding.hex', 'p2wsh-spend.hex', 978_243, 978_245, 'p2wsh-first', 80, 'Foundry USA Pool'),
    (MAIN, 'p2wsh-2-funding.hex', 'p2wsh-2-spend.hex', 978_320, 978_324, 'p2wsh-first', 80, 'SpiderPool/'),
    (OLD, 'p2wsh-80-funding.hex', 'p2wsh-80-spend.hex', 978_454, 978_456, 'p2wsh-nopins-90', 80, 'Luxor Tech'),
    (MAIN, 'pins-88-1-funding.hex', 'pins-88-1-spend.hex', 978_540, 978_542, 'p2wsh-pins', 88, '/F2Pool/'),
    (MAIN, 'legacy-124-1-funding.hex', 'legacy-124-1-spend.hex', 978_535, 978_560, 'legacy-four-206', 124, 'MARA Pool'),
]
SPENDS = {'9e663c2323a03d2f1aa9580739eeb1b0401c2fd8ee7ba8a5fefe806e8d478448', '664cbbc55362fcd6bd5dda5ae4dea346a09c911b27593a64a68f9b925e8f01ac',
          'aa73b4816285c47069c989753a756c0afe24924a7140fd4456d8c1459e3bc8b7', 'fa160ab0659890d7d6945f63fd84448b074f1592d476b4fed931254778cd57b4',
          'ec6e77343c41b96a5bd141687aabf792ef4d2dd151bb6d439701372249b445f2'}


# ---------------------------------------------------------------- 1. from the hex
def from_hex(cat):
    print('The mainnet transactions, classified and checked from their hex')
    for folder, ff, sf, _, _, layout, level, _ in KNOWN:
        fh, sh = hexof(folder, ff), hexof(folder, sf)
        fund, tx = parse_tx(bytes.fromhex(fh)), parse_tx(bytes.fromhex(sh))
        inp = tx.inputs[0]; value, spk = fund.outputs[inp.vout]
        mode = 'segwit' if inp.witness else 'legacy'
        cls = cat.classify(inp.witness[-1] if inp.witness else spk, mode)
        test(f'{sf}: {tx.txid()[:16]}.. is {mode}, {layout}, level {level}',
             cls is not None and (cls['layout'], cls['level'], cls['family'].mode) == (layout, level, mode),
             cls and f"{cls['layout']}, level {cls['level']}, D {cls['D']}")
        checks, det = scan.verify_spend(tx, sh, 0, spk, value, cls, mode)
        want = {'model', 'consensus', 't_lengths'} | ({'script_hash', 'relay', 'rebuilt'} if mode == 'segwit' else set()) \
            | ({'arrangements'} if layout.startswith('p2wsh-pins') else set())
        test('  every check passes', set(checks) == want and all(checks[k] is True or (k == 'consensus' and not LIBRARY) for k in want),
             f"{checks}; T {det.get('t_lengths')}" + (f"; {det['arrangements']} arrangements" if 'arrangements' in det else ''))
        bad = Tx(tx.version, tx.locktime); bad.inputs = tx.inputs; bad.outputs = [(tx.outputs[0][0] - 1, tx.outputs[0][1])] + tx.outputs[1:]
        bc, _ = scan.verify_spend(bad, bad.serialize().hex(), 0, spk, value, cls, mode)
        test('  the same spend paying one satoshi less: the model and the consensus library refuse it',
             bc['model'] is False and bc['consensus'] is not True and not scan.all_ok(bc), f"model {bc['model']}, consensus {bc['consensus']}")
        if mode == 'legacy':
            c2 = cat.classify(fund.outputs[inp.vout][1], 'legacy')
            test('  the funding output classifies as the same layout and level', c2 and (c2['layout'], c2['level']) == (layout, level))


def tag_locks(cat):
    print('The lock with tags over groups: its levels by their scripts, and a spend of each layout at test lengths')
    names = {}
    for b, (limits, n, sched, sizes, cap) in sorted(p2wsh_tags.LEVELS.items()):
        cls = cat.classify(p2wsh_tags.TagLock.level(b).script, 'segwit')
        names[b] = cls and cls['layout']
        if not (cls and cls['layout'] == f'p2wsh-tags-{sizes}' and cls['level'] == b and cls['D'] == list(limits)
                and cls['family'].p.cap == cap and abs(scan.forgery_bits(cls) - b) < 0.01):
            test(f'level {b} classifies as p2wsh-tags-{sizes}, level {b}, with its bound', False, f'{cls}')
    test('each of the 10 levels classifies as its layout and level, with a bound of its whole bits',
         len(names) == 10 and set(names.values()) == {'p2wsh-tags-422', 'p2wsh-tags-224', 'p2wsh-tags-424'}, f'{names}')
    for b in (80, 79, 77):
        lock = p2wsh_tags.TagLock.level(b, test=True)
        fund = Tx(2, 0); fund.inputs.append(Input('11' * 32, 0, 0xfffffffd)); fund.outputs = [(100_000, scan.p2wsh_spk(lock.script))]
        tx = Tx(2, 0); tx.inputs.append(Input(fund.txid(), 0, 0xfffffffd)); tx.outputs = [(99_000, b'\x00\x14' + bytes(20))]
        sol, tries = lock.search(tx, 100_000)
        tx.inputs[0].witness = wit = lock.witness(tx, 100_000, sol)
        spk = scan.p2wsh_spk(lock.script)
        cls = cat.classify(lock.script, 'segwit')
        name = f'p2wsh-tags-{lock.sizes}'
        checks, det = scan.verify_spend(tx, tx.serialize().hex(), 0, spk, 100_000, cls, 'segwit')
        want = {'model', 'consensus', 't_lengths', 'script_hash', 'relay', 'rebuilt', 'arrangements'}
        test(f'{name} at test lengths: its layout with level null, D read from the script; every check passes',
             cls and cls['layout'] == name and cls['level'] is None and cls['D'] == [59] * lock.h and set(checks) == want
             and all(checks[k] is True or (k == 'consensus' and not LIBRARY) for k in want) and scan.all_ok(checks)
             and det['arrangements'] == lock.left and det['cutoff'] == lock.cutoff and det['forgery_bits_spend'] is not None,
             f"{checks}; {det.get('arrangements')} arrangements, the cap is {det.get('cutoff')}")
        bad = Tx(2, tx.locktime); bad.inputs = tx.inputs; bad.outputs = [(98_999, tx.outputs[0][1])]
        bc, _ = scan.verify_spend(bad, bad.serialize().hex(), 0, spk, 100_000, cls, 'segwit')
        test('  the same spend paying one satoshi less: the model and the consensus library refuse it',
             bc['model'] is False and bc['consensus'] is not True and not scan.all_ok(bc), f"model {bc['model']}, consensus {bc['consensus']}")
        w = list(wit); w[1], w[2] = w[2], w[1]
        t2 = Tx(2, tx.locktime); t2.inputs.append(Input(fund.txid(), 0, tx.inputs[0].sequence, witness=w)); t2.outputs = tx.outputs
        bc, _ = scan.verify_spend(t2, t2.serialize().hex(), 0, spk, 100_000, cls, 'segwit')
        test('  two groups\' tags exchanged: refused, and the entry is not ok', bc['model'] is False and bc['consensus'] is not True and not scan.all_ok(bc))
    # a spend the script accepts that leaves more than the cap: found by the plain search, without the lock's own filter
    lock = p2wsh_tags.TagLock.level(80, test=True); spk = scan.p2wsh_spk(lock.script); cls = cat.classify(lock.script, 'segwit')
    over = None
    for k in range(40):                                   # another outpoint each time: another search
        if over: break
        tx = Tx(2, 0); tx.inputs.append(Input('22' * 32, k, 0xfffffffd)); tx.outputs = [(99_000, b'\x00\x14' + bytes(20))]
        lock.cutoff = 10 ** 6
        try:
            sol, _ = lock.search(tx, 100_000); wit = lock.witness(tx, 100_000, sol)
        finally:
            lock.cutoff = 1
        if lock.left > 1: over = (tx, wit)
    if over is None:
        skip('a spend over the cap', 'none found in 40 searches')
    else:
        tx, wit = over; tx.inputs[0].witness = wit
        checks, det = scan.verify_spend(tx, tx.serialize().hex(), 0, spk, 100_000, cls, 'segwit')
        test('a spend the script accepts that leaves more than the cap of 1: the model accepts it, the arrangements check is false, the entry is not ok',
             checks['model'] is True and checks['arrangements'] is False and det['arrangements'] == 2 and not scan.all_ok(checks),
             f"{checks}; {det.get('arrangements')} counted (to the cap + 1)")


def old_levels():
    print('The levels of the lock without pins, against ../implementation-main/qsb2/p2wsh.py')
    src = open(os.path.join(ROOT, '..', 'implementation-main', 'qsb2', 'p2wsh.py')).read()
    tree = ast.parse(src)
    node = next(n for n in tree.body if isinstance(n, ast.Assign) and getattr(n.targets[0], 'id', '') == 'LEVELS')
    got = eval(compile(ast.Expression(node.value), 'p2wsh.py', 'eval'), {})
    test('scan.P2WSH_NOPIN_LEVELS is that table', {b: (tuple(L), n) for b, (L, n) in got.items()} == scan.P2WSH_NOPIN_LEVELS)


def false_positives(cat):
    print('Ordinary transactions give no match')
    pub = b'\x02' + bytes(31) + b'\x01'
    ms = num(2) + push(pub) * 3 + num(3) + bytes([OP_CHECKMULTISIG])
    test('a 2-of-3 multisig witness script', cat.classify(ms, 'segwit') is None)
    test('a large OP_RETURN output (5,000 bytes)', cat.classify(b'\x6a\x4d\x88\x13' + bytes(5000), 'legacy') is None)
    test('a P2WPKH output', cat.classify(b'\x00\x14' + bytes(20), 'legacy') is None)
    many = b''.join(push(hashlib.sha1(b'%d' % i).digest()) for i in range(40)) + b'\x75' * 40 + b'\x51'
    test('forty 20-byte pushes with no signature blocks', cat.classify(many, 'legacy') is None)
    weird = many + bytes([0xab]) + push(pub) + bytes([0xad])
    c = cat.classify(weird, 'legacy')
    test('forty 20-byte pushes then OP_CODESEPARATOR and OP_CHECKSIGVERIFY: "unknown"', c and c['layout'] == 'unknown')


# ---------------------------------------------------------------- 2. a chain served by a stand-in for the RPC
def btc(sats):
    return Decimal(sats) / Decimal(100_000_000)


class FakeNode:
    """Enough of Bitcoin Core's RPC for the scanner: blocks of given transactions at given heights, empty blocks
    between, and prevouts from earlier outputs in the chain (others are stand-ins with no known value)."""

    def __init__(self, txs_at, tip, salt=b'', miners=None):
        self.txs_at, self.tip, self.salt, self.miners = txs_at, tip, salt, miners or {}
        self.calls = 0
        self._build()

    def _build(self):
        self.hash, self.blocks, outs = {}, {}, {}
        prev = None
        for h in range(self.tip + 1):
            salt = self.salt if h >= getattr(self, 'fork', 1 << 40) else b''
            hh = hashlib.sha256(b'%d' % h + salt).hexdigest()
            self.hash[h] = hh
            if h < min(self.txs_at, default=0) - 2:
                prev = hh; continue
            txs = []
            tag = self.miners.get(h, 'stand-in pool').encode()
            cb = (b'\x03' + h.to_bytes(3, 'little') + tag).hex()
            txs.append(dict(txid=hashlib.sha256(b'cb%d' % h + salt).hexdigest(), hex='', vin=[dict(coinbase=cb)], vout=[]))
            for raw in self.txs_at.get(h, []):
                t = parse_tx(bytes.fromhex(raw)); txid = t.txid()
                vin, known = [], True
                for i in t.inputs:
                    pv = outs.get((i.txid, i.vout))
                    if pv is None: known = False; pv = (0, b'\x00\x14' + bytes(20), 1)
                    v = dict(txid=i.txid, vout=i.vout, prevout=dict(value=btc(pv[0]), height=pv[2], scriptPubKey=dict(hex=pv[1].hex())))
                    if i.witness: v['txinwitness'] = [x.hex() for x in i.witness]
                    vin.append(v)
                vout = [dict(n=n, value=btc(v), scriptPubKey=dict(hex=spk.hex())) for n, (v, spk) in enumerate(t.outputs)]
                fee = sum(outs[(i.txid, i.vout)][0] for i in t.inputs) - sum(v for v, _ in t.outputs) if known else None
                txs.append(dict(txid=txid, hex=raw, vsize=t.vsize(), vin=vin, vout=vout, **({'fee': btc(fee)} if fee is not None else {})))
                for n, (v, spk) in enumerate(t.outputs): outs[(txid, n)] = (v, spk, h)
            self.blocks[hh] = dict(hash=hh, height=h, time=1_764_000_000 + 600 * h, previousblockhash=prev, tx=txs)
            prev = hh

    def reorg(self, at, txs_at, salt):
        self.fork, self.salt, self.txs_at = at, salt, txs_at
        self._build()

    def call(self, method, *p):
        self.calls += 1
        if method == 'getblockchaininfo': return dict(chain='main', pruned=False)
        if method == 'getblockcount': return self.tip
        if method == 'getbestblockhash': return self.hash[self.tip]
        if method == 'getblockhash': return self.hash[p[0]]
        if method == 'getblockheader':
            b = self.blocks[p[0]]; return dict(hash=b['hash'], height=b['height'], previousblockhash=b['previousblockhash'])
        if method == 'getblock':
            b = self.blocks[p[0]]
            return b if p[1] == 3 else dict(hash=b['hash'], height=b['height'], time=b['time'], tx=[t['txid'] for t in b['tx']])
        if method == 'getrawtransaction':
            t = next(t for t in self.blocks[p[2]]['tx'] if t['txid'] == p[0]); return t
        raise scan.RPCError(method, -32601, 'not in the stand-in')

    def batch(self, calls):
        return [self.call(*c) for c in calls]


def unspent_legacy_tx():
    """A funding of a fresh Legacy lock at level 132 that nobody spends, from a stand-in input."""
    lk = legacy_four.Lock.level(132)
    t = Tx(2, 0); t.inputs.append(Input('ab' * 32, 0, 0xfffffffd, witness=[bytes(71), bytes(33)]))
    t.outputs = [(50_000, lk.script)]
    return t.serialize().hex()


def ordinary_txs():
    """A P2WPKH payment, a spend of a 2-of-3 P2WSH multisig, and a transaction with a 5,000-byte OP_RETURN."""
    pub = b'\x02' + bytes(31) + b'\x01'
    ms = num(2) + push(pub) * 3 + num(3) + bytes([OP_CHECKMULTISIG])
    a = Tx(2, 0); a.inputs.append(Input('cd' * 32, 1, witness=[bytes(71), pub])); a.outputs = [(10_000, b'\x00\x14' + bytes(20))]
    b = Tx(2, 0); b.inputs.append(Input('ce' * 32, 0, witness=[b'', bytes(71), bytes(72), ms])); b.outputs = [(9_000, b'\x00\x20' + bytes(32))]
    c = Tx(2, 0); c.inputs.append(Input('cf' * 32, 0, witness=[bytes(71), pub])); c.outputs = [(0, b'\x6a\x4d\x88\x13' + bytes(5000))]
    return [x.serialize().hex() for x in (a, b, c)]


def strip(d):
    d = json.loads(json.dumps(d)); d.pop('updated', None); return d


def fake_chain(cat):
    print('A scan from 978,243 over a stand-in chain with the mainnet transactions at their heights')
    txs_at = {}
    for folder, ff, sf, fh, sh, *_ in KNOWN:
        txs_at.setdefault(fh, []).append(hexof(folder, ff)); txs_at.setdefault(sh, []).append(hexof(folder, sf))
    txs_at.setdefault(978_400, []).extend(ordinary_txs())
    unspent = unspent_legacy_tx(); txs_at.setdefault(978_500, []).append(unspent)
    miners = {sh: tag for *_, sh, _, _, tag in KNOWN}
    node = FakeNode(txs_at, 978_600, miners=miners)
    tmp = tempfile.mkdtemp(prefix='qsb2-scan-')
    path = os.path.join(tmp, 'index.json')
    try:
        quiet = lambda *a: None
        sc = scan.Scanner(node, path, quiet, cat); sc.sync(978_243); sc.write()
        d = json.load(open(path))
        sp = {e['txid']: e for e in d['entries'] if e['kind'] == 'spend'}
        fu = {e['txid']: e for e in d['entries'] if e['kind'] == 'funding'}
        test('the five spends of the acceptance set are found, and no other spend', set(sp) == SPENDS, f'{len(sp)} spends')
        for folder, ff, sf, fh, sh, layout, level, tag in KNOWN:
            s = parse_tx(bytes.fromhex(hexof(folder, sf))); e = sp.get(s.txid())
            f = fu.get(s.inputs[0].txid)
            good = (e and e['layout'] == layout and e['level'] == level and e['height'] == sh and e['ok']
                    and all(v is True or (k == 'consensus' and not LIBRARY) for k, v in e['checks'].items())
                    and f and f['height'] == fh and f['spent_by'] and f['spent_by']['txid'] == s.txid()
                    and e['funding']['txid'] == f['txid'])
            test(f'{sf}: {layout}, level {level}, block {sh:,}; its funding at {fh:,} linked both ways; every check true', bool(good),
                 e and f"fee {e['fee']}, vsize {e['vsize']}, miner {e['miner']}")
        lf = fu.get('7a7d29122b77a77e42b7f3f2f371ceb9d34dfcf071fdf61e899c2568793c1f21')
        test('the Legacy funding is found by its output, not derived from the spend, with its fee', lf and lf['derived'] is False
             and lf['fee'] is None and lf['height'] == 978_535)
        un = fu.get(parse_tx(bytes.fromhex(unspent)).txid())
        test('a funded Legacy lock that is unspent is listed as unspent, at level 132', un and un['spent_by'] is None and un['level'] == 132
             and un['layout'] == 'legacy-four-222')
        test('nothing else: 5 spends and 6 fundings; the ordinary transactions give no entry', len(d['entries']) == 11,
             f"{len(d['entries'])} entries")
        test('ordered by height, then position in the block', [scan.sort_key(e) for e in d['entries']] == sorted(scan.sort_key(e) for e in d['entries']))
        test('the tip and the last 12 block hashes are stored', d['tip']['height'] == 978_600 and len(d['recent_blocks']) == 12
             and d['recent_blocks'][-1] == [978_600, node.hash[978_600]])
        test('the miner tag and pool are read from the coinbase', sp['ec6e77343c41b96a5bd141687aabf792ef4d2dd151bb6d439701372249b445f2']['miner']['pool'] == 'MARA Pool'
             and sp['fa160ab0659890d7d6945f63fd84448b074f1592d476b4fed931254778cd57b4']['miner']['pool'] == 'F2Pool')
        first = strip(d)
        sc = scan.Scanner(node, path, quiet, cat); sc.sync(); sc.write()
        test('restarted: it continues from the stored tip, and the index is unchanged', strip(json.load(open(path))) == first)
        sc = scan.Scanner(node, path, quiet, cat); sc.sync(978_300); sc.write()
        test('--from below the tip rescans that range, and the index comes out the same', strip(json.load(open(path))) == first)
        # a reorg at 978,541, five blocks below a tip of 978,546: the spend with pins moves from 978,542 to 978,544
        os.unlink(path)
        node = FakeNode(txs_at, 978_546, miners=miners)
        sc = scan.Scanner(node, path, quiet, cat); sc.sync(978_243); sc.write()
        moved = dict(txs_at); pins_spend = hexof(MAIN, 'pins-88-1-spend.hex')
        moved[978_542] = [x for x in moved[978_542] if x != pins_spend]; moved[978_544] = [pins_spend]
        node.reorg(978_541, moved, b'fork'); node.tip = 978_547; node._build()
        sc = scan.Scanner(node, path, quiet, cat); sc.sync(); sc.write()
        d2 = json.load(open(path))
        e = next((e for e in d2['entries'] if e['txid'] == 'fa160ab0659890d7d6945f63fd84448b074f1592d476b4fed931254778cd57b4'), None)
        f = next((e for e in d2['entries'] if e['txid'] == '0f48e4ae9a71dc1848fe33c69057a09d33b640bb22e38e91bcf74565cc14266a'), None)
        test('a reorg below the stored tip: the spend moves to its new block, and its funding follows the link',
             e and e['height'] == 978_544 and e['block_hash'] == node.hash[978_544] and f and f['spent_by']['height'] == 978_544
             and len(d2['entries']) == 10 and d2['tip']['hash'] == node.hash[978_547], e and f"block {e['height']:,}, {len(d2['entries'])} entries")
        # a reorg that drops it altogether
        gone = dict(moved); gone[978_544] = []
        node.reorg(978_543, gone, b'fork2'); node._build()
        sc = scan.Scanner(node, path, quiet, cat); sc.sync(); sc.write()
        d3 = json.load(open(path))
        test('a reorg that drops the spend: the spend and its funding, known only by it, are gone',
             not any(e['txid'] in ('fa160ab0659890d7d6945f63fd84448b074f1592d476b4fed931254778cd57b4',
                                   '0f48e4ae9a71dc1848fe33c69057a09d33b640bb22e38e91bcf74565cc14266a') for e in d3['entries'])
             and len(d3['entries']) == 8, f"{len(d3['entries'])} entries")
        empty = os.path.join(tmp, 'empty.json')
        sc = scan.Scanner(FakeNode({}, 5), empty, quiet, cat); sc.sync(0); sc.write()
        test('an empty chain gives an empty index with its tip', json.load(open(empty))['entries'] == [] and json.load(open(empty))['tip']['height'] == 5)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


# ---------------------------------------------------------------- 3. regtest
def regtest():
    print('On regtest: a SegWit lock with tags and one with pins at level 64\'s real lengths, one of 88 commitments and 6 pins, a Legacy lock at D = 58; scanned over RPC')
    if not os.environ.get('BITCOIN_BIN'):
        skip('regtest end to end', 'BITCOIN_BIN not set'); return
    from qsb2 import cli, solver as sv
    from qsb2.tx import p2wsh_address
    if not sv.default_solver():
        skip('regtest end to end', 'solver/ not built: run solver/build.sh'); return
    node = check.Node(port=18799)
    tmp = tempfile.mkdtemp(prefix='qsb2-scan-')
    index = os.path.join(tmp, 'index.json')
    cookie = os.path.join(node.dir, 'regtest', '.cookie')

    def run_scan(*extra):
        p = subprocess.run([sys.executable, '-m', 'qsb2', 'scan', '--chain', 'regtest', '--cookie', cookie,
                            '--rpc-url', f'http://127.0.0.1:{node.port}', '--index', index, *extra],
                           cwd=ROOT, capture_output=True, text=True)
        if p.returncode: print(p.stdout, p.stderr)
        return p.returncode == 0, json.load(open(index)) if os.path.exists(index) else None
    try:
        log = lambda *a: None
        # Legacy, D = 58: funded and spent with generateblock (both nonstandard)
        lk = legacy_four.Lock.level(124, D=(58,) * 4)
        u = next(x for x in node.call('listunspent') if x['amount'] >= 1)
        f = Tx(2, 0); f.inputs.append(Input(u['txid'], u['vout'], 0xfffffffd))
        f.outputs = [(2_000_000, lk.script), (round(u['amount'] * 1e8) - 2_000_000 - 50_000, node.spk(node.addr))]
        signed = node.call('signrawtransactionwithwallet', f.serialize().hex())
        node.call('generateblock', node.addr, [signed['hex']])
        fid, vout, amt = cli.parse_funding(bytes.fromhex(signed['hex']), lk.script)
        ltx, _ = cli.legacy_build_spend(lk, (fid, vout), [(amt - 20_000, node.spk(node.addr))], log=log)
        node.call('generateblock', node.addr, [ltx.serialize().hex()])
        # SegWit with pins, the layout of levels 87 and 95 (8 positions, 88 commitments, 6 pins), at test lengths
        p8 = p2wsh_pins.PinLock.level(87, test=True)
        eid = node.call('sendtoaddress', p2wsh_address('regtest', p8.script), 0.001)
        efund = parse_tx(bytes.fromhex(node.call('gettransaction', eid)['hex']))
        ev = next(i for i, (v, spk) in enumerate(efund.outputs) if spk == scan.p2wsh_spk(p8.script))
        node.call('generatetoaddress', 1, node.addr)
        etx = cli.p2wsh_build_spend(p8, 'regtest', f'{eid}:{ev}', efund.outputs[ev][0], node.call('getnewaddress'), 2_000, log=log)
        node.call('sendrawtransaction', etx.serialize().hex())
        node.call('generatetoaddress', 1, node.addr)
        # SegWit with tags over groups, the lock a new vault gets, at level 64's real lengths: relayed and mined
        tl = p2wsh_tags.TagLock.level(64)
        tid = node.call('sendtoaddress', p2wsh_address('regtest', tl.script), 0.001)
        tfund = parse_tx(bytes.fromhex(node.call('gettransaction', tid)['hex']))
        tv = next(i for i, (v, spk) in enumerate(tfund.outputs) if spk == scan.p2wsh_spk(tl.script))
        node.call('generatetoaddress', 1, node.addr)
        ttx = cli.p2wsh_build_spend(tl, 'regtest', f'{tid}:{tv}', tfund.outputs[tv][0], node.call('getnewaddress'), 2_000, log=log)
        node.call('sendrawtransaction', ttx.serialize().hex())
        node.call('generatetoaddress', 1, node.addr)
        # SegWit with pins, level 64's real lengths: relayed through the mempool
        pl = p2wsh_pins.PinLock.level(64)
        sid = node.call('sendtoaddress', p2wsh_address('regtest', pl.script), 0.001)
        sfund = parse_tx(bytes.fromhex(node.call('gettransaction', sid)['hex']))
        sv_ = next(i for i, (v, spk) in enumerate(sfund.outputs) if spk == scan.p2wsh_spk(pl.script))
        node.call('generatetoaddress', 1, node.addr)
        stx = cli.p2wsh_build_spend(pl, 'regtest', f'{sid}:{sv_}', sfund.outputs[sv_][0], node.call('getnewaddress'), 2_000, log=log)
        node.call('sendrawtransaction', stx.serialize().hex())
        ok, d = run_scan('--mempool')
        mp = d and [e for e in d['mempool'] if e['txid'] == stx.txid()]
        test('--mempool lists the SegWit spend while it is unconfirmed, checked', ok and mp and mp[0]['ok'] and mp[0]['level'] == 64,
             mp and f"{mp[0]['checks']}")
        node.call('generatetoaddress', 1, node.addr)
        sblock = node.call('getbestblockhash'); sheight = node.call('getblockcount')
        ok, d = run_scan('--mempool')
        by = {(e['txid'], e['kind']): e for e in d['entries']} if d else {}
        ls, lf = by.get((ltx.txid(), 'spend')), by.get((fid, 'funding'))
        test('the Legacy lock at D = 58: its layout with level null, D read from the script; every check true',
             ok and ls and ls['layout'] == 'legacy-four-206' and ls['level'] is None and ls['D'] == [58] * 4 and ls['ok']
             and all(v is True or (k == 'consensus' and not LIBRARY) for k, v in ls['checks'].items()),
             ls and f"{ls['layout']}, D {ls['D']}, {ls['checks']}")
        test('  its funding is found by its output and linked to the spend', lf and not lf['derived'] and lf['spent_by']['txid'] == ltx.txid())
        ss, sf = by.get((stx.txid(), 'spend')), by.get((sid, 'funding'))
        test('the SegWit spend with pins: level 64, every check true, in its block', ss and ss['level'] == 64 and ss['ok']
             and ss['block_hash'] == sblock and ss['height'] == sheight and ss['details']['arrangements'] <= 120,
             ss and f"{ss['checks']}, {ss['details'].get('arrangements')} arrangements")
        test('  its funding is read from the prevout, with its block', sf and sf['derived'] and sf['height'] == sheight - 1
             and sf['spent_by']['txid'] == stx.txid() and sf['block_hash'] and sf['fee'] is not None)
        es = by.get((etx.txid(), 'spend'))
        test('the SegWit spend with 88 commitments and 6 pins: its layout, D read from the script, every check true',
             es and es['layout'] == 'p2wsh-pins-88' and es['D'] == [59] * 8 and es['ok']
             and all(v is True or (k == 'consensus' and not LIBRARY) for k, v in es['checks'].items()) and 'arrangements' in es['checks'],
             es and f"{es['layout']}, level {es['level']}, D {es['D']}, {es['checks']}")
        ts = by.get((ttx.txid(), 'spend'))
        test('the SegWit spend with tags over groups: its layout, level 64, every check true, one arrangement left',
             ts and ts['layout'] == 'p2wsh-tags-422' and ts['level'] == 64 and ts['ok']
             and all(v is True or (k == 'consensus' and not LIBRARY) for k, v in ts['checks'].items())
             and ts['details']['arrangements'] == 1 and ts['details']['cutoff'] == 1,
             ts and f"{ts['layout']}, level {ts['level']}, {ts['checks']}")
        test('  nothing else on the chain', len(d['entries']) == 8 and d['mempool'] == [], f"{len(d['entries'])} entries")
        # a reorg of the block with the SegWit spend: an empty block in its place
        node.call('invalidateblock', sblock)
        node.call('generateblock', node.addr, [])
        ok, d = run_scan('--mempool')
        test('reorg: the block with the spend replaced by an empty one; the spend and its funding are gone from the chain, '
             'and the spend is back in the mempool', ok and not any(e['txid'] in (stx.txid(), sid) for e in d['entries'])
             and len(d['entries']) == 6 and any(e['txid'] == stx.txid() for e in d['mempool'])
             and d['tip']['hash'] == node.call('getbestblockhash'))
        node.call('generatetoaddress', 1, node.addr)
        ok, d = run_scan()
        e = next((e for e in d['entries'] if e['txid'] == stx.txid()), None)
        test('  mined again one block later: the entry is back, at its new height', ok and e and e['height'] == sheight + 1 and e['ok'])
    finally:
        node.stop(); shutil.rmtree(tmp, ignore_errors=True)


# ---------------------------------------------------------------- 3. Esplora sources, stand-ins
def raw_block(height, prev, txs, salt=b''):
    """A raw block at regtest's target: a coinbase with the height (BIP 34) and a witness commitment, then txs."""
    cb = Tx(1)
    cb.inputs = [Input('00' * 32, 0xffffffff, script_sig=bytes([3]) + height.to_bytes(3, 'little') + salt, witness=[bytes(32)])]
    wroot = esplora.merkle([bytes(32)] + [sha256d(t) for t in txs])
    cb.outputs = [(50 * 10 ** 8, b'\x51'), (0, bytes.fromhex('6a24aa21a9ed') + sha256d(wroot + bytes(32)))]
    raws = [cb.serialize()] + txs
    root = esplora.merkle([sha256d(parse_tx(r).serialize(False)) for r in raws])
    for nonce in range(1 << 16):
        hdr = (0x20000000).to_bytes(4, 'little') + bytes.fromhex(prev)[::-1] + root + (1_700_000_000 + height).to_bytes(4, 'little') \
            + (0x207fffff).to_bytes(4, 'little') + nonce.to_bytes(4, 'little')
        if int.from_bytes(sha256d(hdr), 'little') <= esplora.target_of(0x207fffff): break
    return sha256d(hdr)[::-1].hex(), hdr + varint(len(raws)) + b''.join(raws)


class FakeEsplora:
    """Two (or more) sources serving one chain of raw blocks; `bad` changes what source k serves for a path."""

    def __init__(self, at, tip, n=2):
        self.n, self.bad, self.hashes, self.raw, self.txs, self.status = n, {}, [], {}, {}, {}
        prev = '00' * 32
        for h in range(tip + 1):
            hsh, raw = raw_block(h, prev, [bytes.fromhex(x) for x in at.get(h, [])])
            self.hashes.append(hsh); self.raw[hsh] = raw; prev = hsh
            for x in at.get(h, []):
                t = parse_tx(bytes.fromhex(x)).txid()
                self.txs[t] = x; self.status[t] = dict(confirmed=True, block_height=h, block_hash=hsh)

    def fetch(self, k, path, binary=False):
        if (k, path) in self.bad: return self.bad[(k, path)]
        p = path.strip('/').split('/')
        if p == ['blocks', 'tip', 'height']: return str(len(self.hashes) - 1)
        if p == ['blocks', 'tip', 'hash']: return self.hashes[-1]
        if p[0] == 'block-height':
            if int(p[1]) >= len(self.hashes): raise LookupError(path)
            return self.hashes[int(p[1])]
        if p[0] == 'block' and p[1] in self.raw:
            return self.raw[p[1]] if p[2] == 'raw' else self.raw[p[1]][:80].hex()
        if p[0] == 'tx' and p[1] in self.txs:
            return self.txs[p[1]] if p[2] == 'hex' else json.dumps(self.status[p[1]])
        raise LookupError(path)


def esplora_chain(cat):
    print('Esplora sources (stand-ins): real raw blocks, checked; changed data refused')
    at, h = {}, 2
    for folder, ff, sf, *_ in KNOWN:
        at[h] = [hexof(folder, ff)]; at[h + 1] = [hexof(folder, sf)]; h += 2
    quiet = lambda *a: None
    logs = []

    def run(fake, start=0):
        src = esplora.Esplora(['https://a.invalid', 'https://b.invalid'][:fake.n], 'regtest', log=logs.append, fetch=fake.fetch, wait=0)
        with tempfile.TemporaryDirectory() as t:
            sc = scan.Scanner(src, os.path.join(t, 'index.json'), quiet, cat)
            src.known_funding = lambda txid, vout: scan.entry_id(txid, 'funding', vout) in sc.by_id
            sc.sync(start); sc.write()
            return json.load(open(os.path.join(t, 'index.json')))

    fake = FakeEsplora(at, 13)
    d = run(fake)
    sp = {e['txid']: e for e in d['entries'] if e['kind'] == 'spend'}
    test('the five spends are found, each with every check true',
         set(sp) == SPENDS and all(e['ok'] and all(v is True or (k == 'consensus' and not LIBRARY) for k, v in e['checks'].items())
                                   for e in sp.values()), f'{len(sp)} spends')
    test('  at their heights and positions, with fees from the spent outputs',
         all(e['height'] == fake.status[e['txid']]['block_height'] and e['position'] == 1 and e['fee'] and e['fee'] > 0 for e in sp.values()))
    fu = [e for e in d['entries'] if e['kind'] == 'funding']
    test('  five fundings, each linked to its spend, the SegWit ones read from their blocks',
         len(fu) == 5 and all(e['spent_by'] and e['spent_by']['txid'] in SPENDS for e in fu)
         and all(e['block_hash'] == fake.hashes[e['height']] and e['position'] == 1 for e in fu if e['derived']))
    test('  the tip is the stand-ins\' tip', d['tip'] == dict(height=13, hash=fake.hashes[13]))

    spend_h = 3; hsh = fake.hashes[spend_h]; raw = fake.raw[hsh]
    flipped = bytearray(raw); flipped[raw.find(parse_tx(bytes.fromhex(at[spend_h][0])).outputs_bytes())] ^= 1   # an output's value
    logs.clear(); fake.bad = {(0, f'/block/{hsh}/raw'): bytes(flipped)}
    d = run(fake)
    test('a block changed by one source: refused (merkle root), the other source\'s used, same index',
         len([e for e in d['entries'] if e['kind'] == 'spend']) == 5 and any('merkle' in str(x) for x in logs))
    fake.bad = {(k, f'/block/{hsh}/raw'): bytes(flipped) for k in (0, 1)}
    try: run(fake); res = 'no error'
    except esplora.Mismatch as e: res = str(e)
    test('  changed by both sources: the scan stops', 'passes its checks' in res, res[:90])

    tx = parse_tx(bytes.fromhex(at[spend_h][0])); w = bytearray(tx.inputs[0].witness[1]); w[0] ^= 1
    tx.inputs[0].witness[1] = bytes(w); i = raw.find(bytes.fromhex(at[spend_h][0]))
    changed = raw[:i] + tx.serialize() + raw[i + len(tx.serialize()):]
    logs.clear(); fake.bad = {(k, f'/block/{hsh}/raw'): changed for k in (0, 1)}
    try: run(fake); res = 'no error'
    except esplora.Mismatch: res = ' '.join(map(str, logs))
    test('a witness changed (the txid is the same): refused by the witness commitment', 'commitment' in res, res[:90])

    fid = parse_tx(bytes.fromhex(at[2][0])).txid()
    fake.bad = {(k, f'/tx/{fid}/hex'): at[4][0] for k in (0, 1)}
    try: run(fake); res = 'no error'
    except esplora.Mismatch as e: res = str(e)
    test('a spent transaction served as another one: refused (its hash is not the txid)', 'no source served transaction' in res, res[:90])

    fake.bad = {(1, '/block-height/13'): fake.hashes[12]}
    try: run(fake); res = 'no error'
    except esplora.Mismatch as e: res = str(e)
    test('sources that keep differing on the tip\'s hash: the scan stops', 'keep differing' in res, res[:90])
    src = esplora.Esplora(['https://a.invalid', 'https://b.invalid'], 'regtest', log=logs.append, fetch=fake.fetch, wait=0)
    fake.bad = {}; src.rpc_getblockcount(); asked = []
    src.fetch = lambda k, path, binary=False: asked.append((k, path)) or fake.fetch(k, path, binary)
    got = [src.rpc_getblockhash(h) for h in range(13, -1, -1)]
    test('  the hashes below the agreed tip follow its headers down, from the first source alone',
         got == fake.hashes[::-1] and all(k == 0 and '/header' in p for k, p in asked) and len(asked) == 13, f'{len(asked)} requests')

    hdr = fake.raw[fake.hashes[0]][:80]
    try: esplora.check_header(hdr, fake.hashes[0], esplora.MIN_WORK['main']); res = 'accepted'
    except esplora.Mismatch as e: res = str(e)
    test('a regtest header on mainnet: too little proof of work', 'too little' in res, res[:90])
    bad = bytearray(hdr); bad[76] ^= 0xff
    try: esplora.check_header(bytes(bad), fake.hashes[0]); res = 'accepted'
    except esplora.Mismatch as e: res = str(e)
    test('a header that does not hash to the agreed hash: refused', 'does not hash' in res)
    fake.bad = {}
    d = run(FakeEsplora(at, 13, n=1))
    test('one source alone works too', len([e for e in d['entries'] if e['kind'] == 'spend']) == 5)
# ---------------------------------------------------------------- 4. the builder's Explorer tab
def unusual(cat):
    """5. Scripts and answers made to stop the scanner or spoil its index: anyone can have any script mined, and a
    source can answer anything. The scan must pass them, and the index must stay strict JSON."""
    print('Unusual scripts and sources: the scan goes on, and the index stays readable')
    from qsb2 import model
    from qsb2.script import parse, OP_SIZE, OP_EQUALVERIFY
    quiet = lambda *a: None                                                         # noqa: E731

    def with_D(script, new):                             # the script with its OP_SIZE <D> OP_EQUALVERIFY constants replaced
        out, k, items = b'', 0, list(parse(script))
        for i, (o, it) in enumerate(items):
            if 0 < i < len(items) - 1 and items[i - 1][0] == OP_SIZE and items[i + 1][0] == OP_EQUALVERIFY and len(it) < 20:
                out += num(new[k]); k += 1
            else:
                out += it                                # an item as it stands in the script, opcode and all
        return out

    def paying(spk, salt):
        t = Tx(2, 0); t.inputs.append(Input(hashlib.sha256(salt).hexdigest(), 0, 0xfffffffd, witness=[bytes(71), bytes(33)]))
        t.outputs = [(20_000, spk)]
        return t

    def strict(path):                                    # as a browser reads it: Infinity and NaN are not JSON
        def no(x): raise ValueError(x)
        return json.loads(open(path).read(), parse_constant=no)

    H, tmp = 978_300, tempfile.mkdtemp(prefix='qsb2-unusual-')
    try:
        lk = legacy_four.Lock.level(124)
        assert with_D(lk.script, list(lk.D)) == lk.script
        honest = paying(lk.script, b'honest')
        blocks = {H: [honest.serialize().hex()]}
        for n, D in enumerate(([200, 56, 56, 56], [150, 150, 150, 150], [2 ** 40, 56, 56, 56], [0, 56, 56, 56], [-5, 56, 56, 56])):
            evil = with_D(lk.script, D)
            assert evil != lk.script and len(evil) >= 4000
            blocks[H + 1 + n] = [paying(evil, b'evil %d' % n).serialize().hex()]
        # a witness that never ran: outputs of a later witness version take any witness. Its last item looks like a lock.
        v2 = b'\x52\x20' + bytes(32)
        com = lambda i: push(hashlib.sha1(b'%d' % i).digest())                      # noqa: E731
        multisig = b''.join(com(i) for i in range(72)) + b'\x00' + b'\x01\x30' + b'\x51' + b'\x00' + b'\xaf' + b'\xab'
        pins = p2wsh_pins.PinLock.level(88).script
        for n, (wit, what) in enumerate((([b'\x01'] * 39 + [multisig], b'multisig'), ([b'\xff' * 8 + b'\x7f'] * 59 + [pins], b'pins'))):
            f = paying(v2, what)
            sp = Tx(2, 0); sp.inputs.append(Input(f.txid(), 0, 0xfffffffd, witness=wit)); sp.outputs = [(19_000, b'\x00\x14' + bytes(20))]
            blocks[H + 10 + 2 * n] = [f.serialize().hex()]; blocks[H + 11 + 2 * n] = [sp.serialize().hex()]
        node = FakeNode(blocks, H + 20)
        idx = os.path.join(tmp, 'index.json')
        sc = scan.Scanner(node, idx, quiet, cat); sc.sync(H - 2); sc.write()
        d = strict(idx)
        test('length tests that no signature can meet (200, 150, 2^40, 0, below 0): the scan passes their blocks',
             d['tip']['height'] == H + 20, f"tip {d['tip']['height']:,}")
        known = [e for e in d['entries'] if e['layout'] != 'unknown']
        test('only the real lock is of a known layout, with its level and bound; the others are of none, with no level',
             [(e['txid'], e['level']) for e in known] == [(honest.txid(), 124)] and isinstance(known[0]['forgery_bits'], (int, float))
             and all(e['level'] is None and e['forgery_bits'] is None for e in d['entries'] if e['layout'] == 'unknown'),
             f"{len(d['entries'])} entries, {len(known)} of a known layout")
        test('the index is strict JSON (no Infinity, no NaN), and a script records at most 16 length tests',
             all(e['D'] is None or (len(e['D']) <= scan.MAX_D and all(1 <= x <= scan.MAX_T for x in e['D'])) for e in d['entries']))
        test('a last witness item that never ran as a script (the output is not its P2WSH) is no spend of a lock',
             not any(e['kind'] == 'spend' for e in d['entries']))
        for name, script, stack in (('more signatures than keys', b'\x00\x01\x30\x51\x00\xaf', []), ('keys below 0', b'\x00\x4f\xaf', []),
                                    ('21 keys', b'\x00' + b'\x01\x15' + b'\xaf', [])):
            try: ok, why, _ = model.run(script, stack, sp, 0, 20_000, legacy=False)
            except Exception as e: ok, why = None, f'{type(e).__name__}: {e}'       # noqa: BLE001
            test(f'the model refuses OP_CHECKMULTISIGVERIFY with {name}, as consensus does', ok is False, why)

        # a block of one transaction replaced, and one more on the new block: the common way a stale block appears
        at = {2: [hexof(MAIN, 'pins-88-1-funding.hex')], 6: [hexof(MAIN, 'pins-88-1-spend.hex')]}
        fake = FakeEsplora(at, 6)
        src = esplora.Esplora(['https://a.invalid', 'https://b.invalid'], 'regtest', log=quiet, fetch=fake.fetch, wait=0)
        idx2 = os.path.join(tmp, 'esplora.json')
        sc = scan.Scanner(src, idx2, quiet, cat)
        src.known_funding = lambda txid, vout: scan.entry_id(txid, 'funding', vout) in sc.by_id
        sc.sync(0); sc.write()
        before = [(e['kind'], e['height']) for e in strict(idx2)['entries']]
        b_hash, b_raw = raw_block(6, fake.hashes[5], [], salt=b'B'); c_hash, c_raw = raw_block(7, b_hash, [], salt=b'C')
        fake.hashes[6] = b_hash; fake.hashes.append(c_hash); fake.raw[b_hash] = b_raw; fake.raw[c_hash] = c_raw
        fake.status[parse_tx(bytes.fromhex(at[6][0])).txid()] = dict(confirmed=False)
        asked = [0]

        def counted(k, path, binary=False):
            asked[0] += 1
            if asked[0] > 300: raise RuntimeError('the scan does not end')
            return fake.fetch(k, path, binary)
        src.fetch = counted
        try: sc.sync(); sc.write(); ended = True
        except RuntimeError: ended = False
        d = strict(idx2)
        test('Esplora sources, running: a one-block reorg is followed (the pass ends, the dropped spend is gone)',
             ended and d['tip'] == dict(height=7, hash=c_hash) and ('spend', 6) in before
             and not any(e['kind'] == 'spend' for e in d['entries']), f"tip {d['tip']['height']}, {asked[0]} requests")

        # one source of two answers an older tip: the index waits, and drops nothing
        fake = FakeEsplora(at, 8)
        src = esplora.Esplora(['https://a.invalid', 'https://b.invalid'], 'regtest', log=quiet, fetch=fake.fetch, wait=0)
        idx3 = os.path.join(tmp, 'lag.json')
        sc = scan.Scanner(src, idx3, quiet, cat)
        src.known_funding = lambda txid, vout: scan.entry_id(txid, 'funding', vout) in sc.by_id
        sc.sync(0); sc.write(); full = strip(strict(idx3))
        fake.bad[(1, '/blocks/tip/height')] = '4'
        sc.sync(); sc.write()
        test('a source that reports an older tip: nothing is rolled back', strip(strict(idx3)) == full and sc.tip_height() == 8)
        for bad, what in (('', 'an empty tip height'), ('<html>', 'a tip height that is no number')):
            fake.bad[(1, '/blocks/tip/height')] = bad
            try: sc.sync(); got = 'no error'
            except ConnectionError as e: got = 'retried later'
            except Exception as e: got = f'{type(e).__name__}'                      # noqa: BLE001
            test(f'{what} from a source is a pass to try again, not the end of the scanner', got == 'retried later', got)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def EXPLORER_SANDBOX(csp):
    """The sandbox directive of a Content-Security-Policy, if any, without allow-same-origin."""
    first = csp.split(';')[0].split()
    return bool(first) and first[0] == 'sandbox' and 'allow-same-origin' not in first


def builder_tab():
    print("The builder's Explorer tab (tools/pqsb_app.py), from a local index")
    sys.path.insert(0, os.path.join(ROOT, 'tools'))
    import pqsb_app as A
    tmp = tempfile.mkdtemp(prefix='qsb2-tab-')
    try:
        idx = os.path.join(tmp, 'index.json')
        node = FakeNode({978_540: [hexof(MAIN, 'pins-88-1-funding.hex')], 978_542: [hexof(MAIN, 'pins-88-1-spend.hex')]}, 978_545)
        sc = scan.Scanner(node, idx, lambda *a: None, scan.Catalogue()); sc.sync(978_543 - 3); sc.write()
        A.api_explorer({'url': idx})
        page = A.explorer_page()
        data = json.loads(page.split('<script id="data" type="application/json">')[1].split('</script>')[0].replace('<\\/', '</'))
        test('the page is explorer/index.html with the index written in, marked as embedded',
             '<title>PQSB Explorer</title>' in page and data['embedded'] and len(data['entries']) == 2 and 'load_error' not in data)
        d = json.load(open(idx)); d['entries'][0]['miner'] = {'pool': '<!--<script></script>&'}; json.dump(d, open(idx, 'w'))
        page = A.explorer_page(); tag = page.split('<script id="data" type="application/json">')[1].split('</script>')[0]
        test('index text cannot end or confuse the embedded data: no <, > or & in it, and it reads back the same',
             not re.search(r'[<>&]', tag) and json.loads(tag)['entries'][0]['miner']['pool'] == '<!--<script></script>&')
        refused = []
        for bad in ('http://example.com/index.json', os.path.join(tmp, 'missing.json'), ''):
            try: A.api_explorer({'url': bad})
            except ValueError: refused.append(bad)
        test('an http address, a missing file and an empty one are refused', len(refused) == 3)
        open(idx, 'w').write('{"not": "an index"}')
        data = json.loads(A.explorer_page().split('<script id="data" type="application/json">')[1].split('</script>')[0])
        test('a file that is not an index gives a message, not a broken page', 'not an explorer index' in data.get('load_error', ''))
        A.STATE.update(folder=tmp, network='main')
        shutil.copy(os.path.join(MAIN, 'pins-88-1-funding.hex'), os.path.join(tmp, 'FUND.hex'))
        shutil.copy(os.path.join(MAIN, 'pins-88-1-spend.hex'), os.path.join(tmp, 'LOCK.spend.hex'))
        got = A.vault_txids()
        test("the vault's funding and spend txids, for the tab's links",
             got == {'funding': '0f48e4ae9a71dc1848fe33c69057a09d33b640bb22e38e91bcf74565cc14266a',
                     'spend': 'fa160ab0659890d7d6945f63fd84448b074f1592d476b4fed931254778cd57b4'})
        html = open(A.EXPLAINER_PAGE, encoding='utf-8').read()
        test('the How it works page loads nothing from outside: no http(s) addresses in src, href or url()',
             not re.search(r'''(src|href)\s*=\s*["']?https?:|url\(\s*["']?https?:|@import''', html))
        # The explorer shows an index downloaded from elsewhere: it must never share an origin or the token with the API.
        test('the Explorer tab is sandboxed in an origin of its own (no allow-same-origin), by its header and its frame',
             EXPLORER_SANDBOX(A.EXPLORER_CSP) and 'allow-same-origin' not in A.PAGE
             and re.search(r'<iframe id="ex_frame"[^>]*\ssandbox="allow-scripts[^"]*"', A.PAGE) is not None)
        test("the explorer page cannot fetch, post a form or be framed by another site; it gets its own key, not the token",
             all(x in A.EXPLORER_CSP for x in ("connect-src 'none'", "form-action 'none'", "frame-ancestors 'self'"))
             and '/explorer?t=' not in A.PAGE and "'/explorer?k='" in A.PAGE and A.EXPLORER_KEY != A.TOKEN)
        test("the builder's own page cannot be framed, post a form or change its base",
             all(x in A.APP_CSP for x in ("frame-ancestors 'none'", "form-action 'none'", "base-uri 'none'")))
        test('the explorer page keeps only index fields of the expected types before it draws them',
             'D = clean(D);' in open(A.EXPLORER_PAGE, encoding='utf-8').read())
        A.STATE['network'] = 'regtest'
        test('no links on regtest, whose transactions are not in a mainnet index', A.vault_txids() == {'funding': None, 'spend': None})
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main():
    cat = scan.Catalogue()
    from_hex(cat); tag_locks(cat); old_levels(); false_positives(cat); fake_chain(cat); esplora_chain(cat); unusual(cat); builder_tab()
    if '--no-regtest' not in sys.argv: regtest()
    print(f'\n{len(FAILED)} failed, {len(SKIPPED)} skipped' + ('' if LIBRARY else '; verifier/ not built: the consensus check was not run'))
    return 1 if FAILED else 0


if __name__ == '__main__':
    sys.exit(main())
