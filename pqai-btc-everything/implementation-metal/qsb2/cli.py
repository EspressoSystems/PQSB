"""python3 -m qsb2 ...: the P2WSH and legacy locks, at the levels of the README.

    count                                    the clamped P2WSH lock against its expected figures, and every level's figures
    check-mainnet                            the P2WSH spends on mainnet, rebuilt and checked from public data

    p2wsh new LOCK.json [--level 80] [--network N]   a lock with fresh secrets; prints the address to fund
    p2wsh spend LOCK.json --outpoint TXID:V --amount SATS --to ADDR --fee SATS [--funding FUND.hex]
                [--solver PATH | --python]   search, check, write LOCK.spend.hex for your own node to broadcast
    p2wsh demo [--level 80] [--real] [--python]      funded, spent, relayed and mined on regtest; test limits unless --real

    legacy new LOCK.json --level 124 [--D 58] [--network N]   the legacy lock with four components
    legacy new LOCK.json --shared --level 138 [--D 58]        an earlier design: one shared table, three components
    legacy fundtx LOCK.json --input TXID:V --input-sats S --value V --change ADDR --fee F [--key KEY.json --prev PREV.hex]
    legacy spend LOCK.json --funding FUND.hex --to ADDR --fee F [--solver PATH | --python]
    legacy demo [--level 124] [--D 58] [--shared] [--solver PATH | --python]   funded, spent and mined on regtest
    legacy rate [--solver PATH]              the search's rates here, and the time to sign at each level

--D sets T's length in the legacy components, one value or one a component: a low-work setting for tests, far below
the level's security. The legacy lock with four components is searched by the solver where it is built for it
(solver/search_metal, on Apple silicon), and otherwise in Python on every core; --python asks for Python. The earlier
designs are searched in Python.

LOCK.json holds the secrets: it is written with mode 600 and must never be committed or shared. A lock is spent
once: the tools refuse a second, different spend, which would show more openings.
"""
import argparse
import hashlib
import json
import math
import os
import sys

from . import (check, ecc, estimates, legacy, legacy_four, legacy_four_solver, legacy_scalars, legacy_shared, model, p2wsh,
               predicate as pr, solver)
from .script import hash160, parse, push_value
from .tx import Tx, Input, parse_tx, script_of_address, p2wsh_address, HRP, dust

ROOT = check.ROOT
P2WSH_LEVELS = [str(b) for b in sorted(p2wsh.LEVELS)] + ['clamped']
LEGACY_LEVELS = [str(b) for b in sorted(legacy_four.LEVELS)]


def _write_secret(path, d, new=True):
    flags = os.O_WRONLY | os.O_CREAT | (os.O_EXCL if new else os.O_TRUNC)
    fd = os.open(path + ('' if new else '.tmp'), flags, 0o600)
    with os.fdopen(fd, 'w') as f: json.dump(d, f, indent=1)
    if not new: os.replace(path + '.tmp', path)


def _spend_path(path):
    return os.path.splitext(path)[0] + '.spend.hex'


# ---------------------------------------------------------------- count and the mainnet check
def cmd_count(a):
    lk = p2wsh.Lock.generate()
    print('P2WSH lock, clamped: (N, h, lambda) = (88, 10, 1), D = 4 x 58 then 6 x 59 [built]')
    print(f'  {len(lk.script):,} bytes, {lk.ops()} operations (expected: 2,165 and 201)')
    print(f'  signer: 2^{math.log2(lk.owner_tries()):.3f} tries a spend, 1 / theta (expected: 2^38.232)')
    print(f'  forger: 2^{math.log2(lk.forgery_bound()):.3f} a try (expected: 2^-80.195)')
    print(f'  the correction delta: 2^{math.log2(pr.delta(58)):.3f} at 58 bytes, 2^{math.log2(pr.delta(59)):.3f} at 59 '
          f'(expected: 2^-90.197 and 2^-82.304)')
    print('\nP2WSH levels: no clamp on the last index [built]; times at the rates of qsb2/estimates.py [estimate]')
    print('  level  positions  commitments  lengths                         bytes  signer      forger a try  RTX 5090        MacBook M3')
    for b in sorted(p2wsh.LEVELS):
        lk = p2wsh.Lock.level(b); g, m = estimates.p2wsh(lk)
        print(f'  {b:<5}  {lk.h:<9}  {lk.n:<11}  {" ".join(map(str, lk.D)):<30}  {len(lk.script):,}  2^{math.log2(lk.owner_tries()):5.2f}    '
              f'2^{math.log2(lk.forgery_bound()):7.2f}     {estimates.when(g):<15} {estimates.when(m)}')
    print('\nLegacy levels: four components [built]; times [estimate]')
    print('  level  D                 t          K    scalars           bytes  ops  signer: total = nonce, subsets               forger    RTX 5090        M3, Python')
    for b in sorted(legacy_four.LEVELS):
        lk = legacy_four.Lock.level(b); f = lk.figures(); g, m = estimates.four(lk)
        tt = ', '.join(f'2^{math.log2(x):.2f}' for x in f['tries'])
        print(f'  {b:<5}  {str(lk.D):<17} {str(lk.t):<10} {lk.K:<4} {str(lk.Ns):<17} {len(lk.script):,}  {lk.ops()}  '
              f'2^{f["log2_tries"]:.2f} = {tt}   2^{f["forgery"]:.2f}  {estimates.when(g):<15} {estimates.when(m)}')
    print('\nAn earlier design, for reference: three components and one shared table [built]; times [estimate]')
    for b, (D, n, size) in legacy_shared.CANDIDATES.items():
        lk = legacy_shared.candidate(b); f = lk.figures()
        print(f'  {b:<5}  {str(D):<13} {n} scalars, a table of {size}: 2^{f["log2_tries"]:.2f} signing trials, 2^{f["forgery"]:.2f} forgery work')

MAINNET_P2WSH = (('p2wsh-funding.hex', 'p2wsh-spend.hex'),              # block 978,245
                 ('p2wsh-2-funding.hex', 'p2wsh-2-spend.hex'))          # block 978,324


def cmd_check_mainnet(a):
    """Every P2WSH spend on mainnet that mainnet/ holds, checked from its two transactions alone."""
    bad = 0
    for k, (f, s) in enumerate(MAINNET_P2WSH, 1):
        print(f'mainnet spend {k} of {len(MAINNET_P2WSH)}')
        bad += _check_mainnet_one(f, s)
    print('RESULT:', f'matches the clamped lock ({len(MAINNET_P2WSH)} spends)' if not bad else 'MISMATCH')
    return 1 if bad else 0


def _check_mainnet_one(fund_file, spend_file):
    d = os.path.join(ROOT, 'mainnet')
    fund_hex = open(os.path.join(d, fund_file)).read().strip()
    spend_hex = open(os.path.join(d, spend_file)).read().strip()
    fund, tx = parse_tx(bytes.fromhex(fund_hex)), parse_tx(bytes.fromhex(spend_hex))
    ok = True

    def say(name, good, detail=''):
        nonlocal ok
        ok &= bool(good)
        print(f"  {'ok  ' if good else 'FAIL'} {name}" + (f'   [{detail}]' if detail else ''))
    inp = tx.inputs[0]; wit = inp.witness; script = wit[-1]
    amount, spk = fund.outputs[inp.vout]
    print(f'spend {tx.txid()}, funding {fund.txid()}:{inp.vout}')
    say('the funding is the output the spend names', inp.txid == fund.txid())
    say(f'the witness script hashes to that output\'s program, {amount:,} sats', spk == b'\x00\x20' + hashlib.sha256(script).digest())
    items = list(parse(script))
    coms = [push_value(o, it) for o, it in items[:88]][::-1]          # pushed C_88 first: C_1 .. C_88 in order
    pub = push_value(*items[-2])
    say('the script is the clamped lock\'s, rebuilt from its 88 commitments and its key', p2wsh.script_of(coms, pub, p2wsh.LIMITS) == script,
        f'{len(script):,} bytes')
    good, why, peak = model.run(script, wit[:-1], tx, 0, amount, legacy=False)
    say('the model runs all 41 signature checks and accepts', good, why)
    lens = []
    for i in range(10):
        T, A, S, B, j = wit[1 + 5 * (9 - i):1 + 5 * (10 - i)]
        rT, rS = ecc.parse_der(T), ecc.parse_der(S)
        lens.append(len(T))
        say(f'position {i}: opening and T on the fixed r, T of {len(T)} bytes', rS[0] == pr.r and rT[0] == pr.r and len(T) == p2wsh.LIMITS[i])
    say('relay rules for P2WSH', not model.p2wsh_relay_rules(wit))
    c = check.consensus(spend_hex, fund_hex, inp.vout)
    say('Bitcoin Core\'s consensus library', c is not False, 'verifier/ not built' if c is None else '')
    print(f'  T at positions 0 to 9: {lens}; locktime {tx.locktime:,}, sequence {inp.sequence:#x}; vsize {tx.vsize():,}, '
          f'fee {amount - sum(v for v, _ in tx.outputs):,} sats')
    return 0 if ok else 1


# ---------------------------------------------------------------- the P2WSH lock
def _p2wsh_lock(level, test=False):
    """A P2WSH lock of a level of p2wsh.LEVELS, or 'clamped': 88 commitments and the clamp on the last index."""
    if level == 'clamped': return p2wsh.Lock.generate(p2wsh.TEST_LIMITS if test else p2wsh.LIMITS, p2wsh.ENTRIES, clamp=True)
    return p2wsh.Lock.level(int(level), test=test)


def cmd_p2wsh_new(a):
    if os.path.exists(a.file): sys.exit(f'{a.file} exists: one file a lock, and a lock is funded once')
    if a.test_limits and a.network == 'main': sys.exit('--test-limits gives almost no security: not on mainnet')
    lock = _p2wsh_lock(a.level, test=a.test_limits)
    _write_secret(a.file, p2wsh.to_json(lock, a.network))
    print(f'{a.file}: {lock.n} commitments, {len(lock.script):,} bytes, {lock.ops()} operations, limits {list(lock.D)}')
    print(f'fund once: {p2wsh_address(a.network, lock.script)}')


def p2wsh_build_spend(lock, network, outpoint, amount, to, fee, how=None, log=print):
    txid, vout = outpoint.split(':')
    out = amount - fee
    if out < 330: raise SystemExit('the fee leaves too little to pay out')
    tx = Tx(2, 0); tx.inputs.append(Input(txid, int(vout)))
    tx.outputs.append((out, script_of_address(to, network)))
    if how == 'python':
        sol, tries = lock.search(tx, amount)
        log(f'  found by Python after {tries:,} tries')
    else:
        path = how or solver.default_solver()
        if not path: raise SystemExit('no solver: run solver/build.sh, or --python for test limits')
        sol, tries, secs = solver.search(lock, tx, amount, path, log=log)
        log(f'  found by {os.path.basename(path)}: {tries:,} tries in {secs:,.0f} s')
    tx.inputs[0].witness = lock.witness(tx, amount, sol)
    return tx


def cmd_p2wsh_spend(a):
    d = json.load(open(a.file))
    if d.get('spent_by') and not a.force: sys.exit(f"this lock already has a spend, {d['spent_by']}: a second would show more openings")
    lock = p2wsh.from_json(d)
    tx = p2wsh_build_spend(lock, d['network'], a.outpoint, a.amount, a.to, a.fee, 'python' if a.python else a.solver)
    good, why, _ = model.run(lock.script, tx.inputs[0].witness[:-1], tx, 0, a.amount, legacy=False)
    c = check.consensus(tx.serialize().hex(), open(a.funding).read().strip(), tx.inputs[0].vout) if a.funding else None
    print(f'model: {why}; consensus library: {_yes(c) if a.funding else "not run (no --funding)"}; '
          f'relay rules: {model.p2wsh_relay_rules(tx.inputs[0].witness) or "all hold"}; vsize {tx.vsize():,}')
    if not good or c is False: sys.exit('not written: a check refused it')
    out = _spend_path(a.file)
    fd = os.open(out, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, 'w') as f: f.write(tx.serialize().hex() + '\n')
    d['spent_by'] = tx.txid(); _write_secret(a.file, d, new=False)
    print(f'{out}: spend {tx.txid()}. ' + ('Broadcast it from your own node.' if a.funding else
          'Run it again with --funding, or check it with verifier/, before you broadcast it.'))


def cmd_p2wsh_demo(a):
    lock = _p2wsh_lock(a.level, test=not a.real)
    print(f'lock: level {a.level}, {lock.n} commitments, {lock.h} positions, {"the clamp" if lock.clamp else "no clamp"}, '
          f'lengths {list(lock.D)}{"" if a.real else " (test limits)"}, {len(lock.script):,} bytes, {lock.ops()} operations')
    node = check.Node()
    try:
        print('node:', node.call('getnetworkinfo')['subversion'])
        addr = p2wsh_address('regtest', lock.script)
        fid = node.call('sendtoaddress', addr, 0.001)
        fund_hex = node.call('gettransaction', fid)['hex']
        fund = parse_tx(bytes.fromhex(fund_hex))
        vout = next(i for i, (v, spk) in enumerate(fund.outputs) if spk == b'\x00\x20' + hashlib.sha256(lock.script).digest())
        node.call('generatetoaddress', 1, node.addr)
        amount = fund.outputs[vout][0]
        tx = p2wsh_build_spend(lock, 'regtest', f'{fid}:{vout}', amount, node.call('getnewaddress'), 2_000,
                               'python' if a.python else None)
        raw = tx.serialize().hex()
        good, why, peak = model.run(lock.script, tx.inputs[0].witness[:-1], tx, 0, amount, legacy=False)
        print(f'spend: {len(tx.inputs[0].witness)} witness items, vsize {tx.vsize():,}; model: {why}; '
              f'consensus library: {_yes(check.consensus(raw, fund_hex, vout))}')
        print('mempool under default relay rules:', check.verdict(node.call('testmempoolaccept', [raw])[0]))
        node.call('sendrawtransaction', raw); node.call('generatetoaddress', 1, node.addr)
        print('mined:', node.call('gettransaction', fid)['confirmations'] == 2 and
              node.call('getrawtransaction', tx.txid(), True, node.call('getbestblockhash'))['confirmations'] == 1)
        bad = Tx(2, tx.locktime); bad.inputs.append(Input(fid, vout, tx.inputs[0].sequence, witness=tx.inputs[0].witness))
        bad.outputs = [(tx.outputs[0][0] - 1, tx.outputs[0][1])]
        print('the same witness paying one satoshi less: model', model.run(lock.script, bad.inputs[0].witness[:-1], bad, 0,
              amount, legacy=False)[1] + ';', 'consensus library', _yes(check.consensus(bad.serialize().hex(), fund_hex, vout)))
    finally:
        node.stop()


# ---------------------------------------------------------------- the legacy lock
def _lengths(D, n):
    if len(D) not in (1, n): sys.exit(f'--D takes one length or {n}')
    return tuple(D) if len(D) == n else (D[0],) * n


def _new_legacy(a):
    if getattr(a, 'shared', False):
        if int(a.level) not in legacy_shared.CANDIDATES: sys.exit(f'--shared has the levels {sorted(legacy_shared.CANDIDATES)}')
        return legacy_shared.candidate(int(a.level), _lengths(a.D, 3) if a.D else None)
    if a.level not in LEGACY_LEVELS: sys.exit(f'the levels are {", ".join(LEGACY_LEVELS)}')
    return legacy_four.Lock.level(int(a.level), _lengths(a.D, 4) if a.D else None)


def _load_legacy(d):
    if d.get('lock') == 'legacy-four': return legacy_four.from_json(d)
    if d.get('lock') == 'legacy-shared': return legacy_shared.from_json(d)
    if d.get('lock') != 'legacy-scalars': sys.exit('not a lock file of a legacy lock')
    return legacy_scalars.from_json(d)


def _to_json(lock, network):
    if isinstance(lock, legacy_four.Lock): return legacy_four.to_json(lock, network)
    return (legacy_shared.to_json if isinstance(lock, legacy_shared.Lock) else legacy_scalars.to_json)(lock, network)


def _describe(lock):
    f = lock.figures()
    if isinstance(lock, legacy_four.Lock):
        return (f'D = {lock.D}, four components: scalar vectors of {", ".join(map(str, lock.Ns))}, a list of {lock.K} '
                f'entries opening {", ".join(map(str, lock.t))}, {len(lock.script):,} bytes, {lock.ops()} operations; '
                f'2^{f["log2_tries"]:.1f} signing trials, 2^{f["forgery"]:.1f} classical forgery work')
    if isinstance(lock, legacy_shared.Lock):
        return (f'D = {lock.D}, committed scalars and one shared table: {lock.N} scalars, a table of {lock.size} entries '
                f'opening {lock.picks[0]} and {lock.picks[1]}, {len(lock.script):,} bytes, {lock.ops()} operations; '
                f'2^{f["log2_tries"]:.1f} signing trials, 2^{f["forgery"]:.1f} classical forgery work')
    return (f'D = {lock.D}, committed scalars: {lock.N} scalars, tables of {lock.n[0]} and {lock.n[1]} opening '
            f'{lock.picks[0]} and {lock.picks[1]}, {len(lock.script):,} bytes, {lock.ops()} operations; '
            f'2^{f["log2_tries"]:.1f} signing trials, 2^{f["forgery"]:.1f} classical forgery work')


def cmd_legacy_new(a):
    if os.path.exists(a.file): sys.exit(f'{a.file} exists: one file a lock, and a lock is funded once')
    lock = _new_legacy(a)
    _write_secret(a.file, _to_json(lock, a.network))
    print(f'{a.file}: {_describe(lock)}')
    print('The output to fund is the whole script as a bare scriptPubKey. Nonstandard: it goes to a miner directly.')
    print('fundtx writes an unsigned funding transaction for signrawtransactionwithwallet.')


def parse_funding(raw, script):
    t = parse_tx(raw)
    hits = [(i, v) for i, (v, spk) in enumerate(t.outputs) if spk == script]
    if not hits: raise SystemExit('no output of this transaction pays the lock')
    return t.txid(), hits[0][0], hits[0][1]


def cmd_legacy_fundtx(a):
    d = json.load(open(a.file)); lock = _load_legacy(d)
    txid, n = a.input.split(':')
    change = a.input_sats - a.value - a.fee
    if change < 0: sys.exit('the input does not cover the value and the fee')
    t = Tx(2, 0); t.inputs.append(Input(txid, int(n), 0xfffffffd))
    t.outputs.append((a.value, lock.script))
    change_script = script_of_address(a.change, d['network'])
    if change >= dust(change_script): t.outputs.append((change, change_script))   # less would be dust there: it goes to the fee
    else: change = 0
    if not a.key:
        print(t.serialize().hex())
        print(f'unsigned: {a.value:,} sats to the lock, change {change:,}, fee {a.fee:,}; about {len(t.serialize()) + 110:,} '
              'bytes once signed. Sign with signrawtransactionwithwallet, or give --key.', file=sys.stderr)
        return
    k = json.load(open(a.key))                       # an ordinary P2WPKH key: {"network", "key", ...}, mode 600
    if k.get('network') != d['network']: sys.exit('the key is for another network than the lock')
    key = int(k['key'], 16); pub = ecc.compress(ecc.mul(key))
    spk = b'\x00\x14' + hash160(pub)
    if a.prev:                                       # the transaction that paid the key: its output and amount
        prev = parse_tx(bytes.fromhex(open(a.prev).read().strip()))
        if prev.txid() != txid: sys.exit('--prev is not the transaction of --input')
        if prev.outputs[int(n)] != (a.input_sats, spk): sys.exit('that output does not pay this key the amount of --input-sats')
    code = b'\x76\xa9\x14' + hash160(pub) + b'\x88\xac'
    r, s = ecc.sign(key, t.bip143_digest(0, code, a.input_sats))
    t.inputs[0].witness = [ecc.der(r, s), pub]
    raw = t.serialize().hex()
    c = check.consensus(raw, open(a.prev).read().strip(), int(n)) if a.prev else None
    print(raw)
    print(f'signed: {t.txid()}; {a.value:,} sats to the lock, change {change:,}, fee {a.fee:,}; {t.vsize():,} vB, '
          f'{a.fee / t.vsize():.2f} sat/vB; consensus library: {_yes(c) if a.prev else "not run (no --prev)"}. '
          'Nonstandard: give it to a miner directly.', file=sys.stderr)
    if c is False: sys.exit('refused by the consensus library')


def legacy_solver_path(lock, how=None):
    """The solver for a legacy lock's search, or None for Python: `how` is a path, 'python', or None for the default
    (search_metal where it is built, for the lock with four components)."""
    if how == 'python' or not isinstance(lock, legacy_four.Lock): return None
    if how:
        if not os.path.exists(how): sys.exit(f'no solver at {how}')
        return how
    return legacy_four_solver.default_solver()


def legacy_build_spend(lock, outpoint, outputs, log=print, how=None):
    path = legacy_solver_path(lock, how)
    if path:
        seq, lt, sol, fig = legacy_four_solver.search(lock, outpoint, outputs, path, log=log)
        log(f'  found in {fig["seconds"]:.1f} s by {os.path.basename(path)} ({sum(fig["solver_seconds"]):.1f} s in the solver): '
            f'{fig["nonce_tries"]:,} nonce tries, {", ".join(f"{x:,}" for x in fig["subset_tries"])} subset tries (whole '
            f'batches); {fig["nonces"]} nonce(s) that passed the first component; scalars {sol["pick"]}')
    else:
        mod = legacy_four if isinstance(lock, legacy_four.Lock) else legacy_shared if isinstance(lock, legacy_shared.Lock) else legacy_scalars
        seq, lt, sol, fig = mod.search(lock, outpoint, outputs, log=log)
        log(f'  found in {fig["seconds"]:.1f} s on {os.cpu_count()} processes: {fig["nonce_tries"]:,} nonce tries, '
            f'{", ".join(f"{x:,}" for x in fig["subset_tries"])} subset tries (whole batches; the subset counts only those of '
            f'finished batches); {fig["nonces"]} nonce(s) that passed the first component; scalars {sol.get("pick", sol.get("pool"))}')
    tx = legacy.spend_tx(outpoint, seq, lt, outputs)
    tx.inputs[0].script_sig = lock.script_sig(tx, sol)
    tx.search_figures = fig
    return tx, sol


def _scriptsig_stack(tx):
    return [push_value(o, it) for o, it in parse(tx.inputs[0].script_sig)]


def cmd_legacy_spend(a):
    d = json.load(open(a.file))
    if d.get('spent_by') and not a.force: sys.exit(f"this lock already has a spend, {d['spent_by']}: a second would show other openings")
    lock = _load_legacy(d)
    fund_hex = open(a.funding).read().strip()
    fid, vout, amt = parse_funding(bytes.fromhex(fund_hex), lock.script)
    outputs = [(amt - a.fee, script_of_address(a.to, d['network']))]
    if outputs[0][0] < 546: sys.exit('the fee leaves too little to pay out')
    print(f'funding {fid}:{vout}, {amt:,} sats; paying {outputs[0][0]:,}, fee {a.fee:,}')
    tx, _ = legacy_build_spend(lock, (fid, vout), outputs, how='python' if a.python else a.solver)
    raw = tx.serialize().hex()
    good, why, peak = model.run(lock.script, _scriptsig_stack(tx), tx, 0)
    c = check.consensus(raw, fund_hex, vout)
    print(f'model: {why}, peak stack {peak}; consensus library: {_yes(c)}; {len(raw) // 2:,} bytes, '
          f'{a.fee / (len(raw) // 2):.2f} sat/vB')
    if not good or c is False: sys.exit('not written: a check refused it')
    out = _spend_path(a.file)
    fd = os.open(out, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, 'w') as f: f.write(raw + '\n')
    d['spent_by'] = tx.txid(); _write_secret(a.file, d, new=False)
    print(f'{out}: spend {tx.txid()}. Nonstandard: give it to a miner directly.')


def cmd_legacy_demo(a):
    lock = _new_legacy(a)
    print(f'lock: {_describe(lock)}')
    node = check.Node()
    try:
        print('node:', node.call('getnetworkinfo')['subversion'])
        u = next(x for x in node.call('listunspent') if x['amount'] >= 1)
        value = 2_000_000
        f = Tx(2, 0); f.inputs.append(Input(u['txid'], u['vout'], 0xfffffffd))
        f.outputs = [(value, lock.script), (round(u['amount'] * 1e8) - value - 30_000, node.spk(node.addr))]
        signed = node.call('signrawtransactionwithwallet', f.serialize().hex()); assert signed['complete']
        fund_hex = signed['hex']
        print('funding, mempool under default relay rules:', check.verdict(node.call('testmempoolaccept', [fund_hex])[0]))
        node.call('generateblock', node.addr, [fund_hex])
        fid, vout, amt = parse_funding(bytes.fromhex(fund_hex), lock.script)
        outputs = [(amt - 20_000, node.spk(node.addr))]
        how = 'python' if a.python else a.solver
        path = legacy_solver_path(lock, how)
        print(f'search: {os.path.basename(path)}' if path else 'search: Python on every core')
        tx, subs = legacy_build_spend(lock, (fid, vout), outputs, how=how)
        raw = tx.serialize().hex()
        good, why, peak = model.run(lock.script, _scriptsig_stack(tx), tx, 0)
        print(f'spend: {len(raw) // 2:,} bytes, {len(_scriptsig_stack(tx))} items; model: {why}, peak stack {peak}; '
              f'consensus library: {_yes(check.consensus(raw, fund_hex, vout))}')
        print('spend, mempool under default relay rules:', check.verdict(node.call('testmempoolaccept', [raw])[0]))
        bad = legacy.spend_tx((fid, vout), tx.inputs[0].sequence, tx.locktime, [(outputs[0][0] - 1, outputs[0][1])])
        bad.inputs[0].script_sig = tx.inputs[0].script_sig
        print('the same scriptSig paying one satoshi less: model', model.run(lock.script, _scriptsig_stack(bad), bad, 0)[1] + ';',
              'consensus library', _yes(check.consensus(bad.serialize().hex(), fund_hex, vout)))
        blk = node.call('generateblock', node.addr, [raw])
        print('spend mined with generateblock:', node.call('getrawtransaction', tx.txid(), True, blk['hash'])['confirmations'] == 1)
        fig = tx.search_figures
        print(f'txid {tx.txid()}; sequence {tx.inputs[0].sequence}, locktime {tx.locktime}; search {fig["seconds"]:.1f} s, '
              f'{fig["nonce_tries"] + sum(fig["subset_tries"]):,} tries')
    finally:
        node.stop()


def cmd_legacy_rate(a):
    """The search's rates for the legacy lock on this machine, and the expected time to sign at every level."""
    lock = legacy_four.Lock.level(124)
    if a.solver: return _legacy_rate_solver(lock, a.solver)
    r, W = legacy_four.rates(lock)
    print(f'Python search of the legacy lock with four components on this machine, {W} processes [measured]')
    for name, (one, allr) in r.items():
        print(f'  {name:<9} {one:>10,.0f} tries a second on one process, {allr:>12,.0f} on {W}')
    rate = [r['nonce'][1], r['subset 1'][1], r['subset 2'][1], r['subset 3'][1]]
    print(f'Expected time to sign on this machine with {W} processes [estimate: the expected tries at these rates]')
    for b in sorted(legacy_four.LEVELS):
        lk = legacy_four.Lock.level(b); q = lk.figures()['tries']
        sec = sum(x / y for x, y in zip(q, rate))
        print(f'  level {b:<4} 2^{math.log2(sum(q)):.2f} tries: {estimates.when(sec)}')


def _legacy_rate_solver(lock, path):
    """The solver's rates at level 124, over a fixed number of tries from the start, and the time to sign each level."""
    if not os.path.exists(path): sys.exit(f'no solver at {path}')
    r = legacy_four_solver.rates(lock, path)
    print(f'{os.path.basename(path)}: the legacy lock with four components at level 124, on this machine [measured]')
    rate = []
    for name in ('nonce', 'subset 1', 'subset 2', 'subset 3'):
        n, s = r[name]
        rate.append(n / s)
        print(f'  {name:<9} {n / s:>14,.0f} tries a second ({n:,} tries in {s:.2f} s)')
    print(f'Expected time to sign on this machine with {os.path.basename(path)} [estimate: the expected tries at these rates]')
    for b in sorted(legacy_four.LEVELS):
        q = legacy_four.Lock.level(b).figures()['tries']
        sec = sum(x / y for x, y in zip(q, rate))
        print(f'  level {b:<4} 2^{math.log2(sum(q)):.2f} tries: {estimates.when(sec)}')


def _yes(v):
    return 'not built' if v is None else ('accepted' if v else 'REFUSED')


def main(argv=None):
    p = argparse.ArgumentParser(prog='python3 -m qsb2', description=__doc__.split('\n')[0],
                                formatter_class=argparse.RawDescriptionHelpFormatter, epilog=__doc__.split('\n', 2)[2])
    sub = p.add_subparsers(dest='cmd', required=True)
    sub.add_parser('count'); sub.add_parser('check-mainnet')
    w = sub.add_parser('p2wsh').add_subparsers(dest='sub', required=True)
    s = w.add_parser('new'); s.add_argument('file'); s.add_argument('--network', default='main', choices=sorted(HRP))
    s.add_argument('--test-limits', action='store_true', help='every position at 59 bytes: for tests only')
    s.add_argument('--level', choices=P2WSH_LEVELS, default='80',
                   help='the forger\'s bound, in bits (see the README); clamped: 88 commitments and the clamp on the last index')
    s = w.add_parser('spend'); s.add_argument('file'); s.add_argument('--outpoint', required=True)
    s.add_argument('--amount', type=int, required=True); s.add_argument('--to', required=True)
    s.add_argument('--fee', type=int, required=True); s.add_argument('--solver'); s.add_argument('--python', action='store_true')
    s.add_argument('--funding', help='the funding transaction as hex, for a check by the consensus library')
    s.add_argument('--force', action='store_true', help=argparse.SUPPRESS)
    s = w.add_parser('demo'); s.add_argument('--python', action='store_true')
    s.add_argument('--level', choices=P2WSH_LEVELS, default='80')
    s.add_argument('--real', action='store_true', help='the level\'s real lengths; without it every position at 59 bytes')
    l = sub.add_parser('legacy').add_subparsers(dest='sub', required=True)
    s = l.add_parser('new'); s.add_argument('file'); s.add_argument('--D', type=int, nargs='+')
    s.add_argument('--level', default='124', help='the legacy lock with four components at this level (README)')
    s.add_argument('--shared', action='store_true', help='the earlier design with one shared table: levels 98 to 138')
    s.add_argument('--network', default='main', choices=sorted(HRP))
    s = l.add_parser('fundtx'); s.add_argument('file'); s.add_argument('--input', required=True)
    s.add_argument('--input-sats', type=int, required=True); s.add_argument('--value', type=int, required=True)
    s.add_argument('--change', required=True); s.add_argument('--fee', type=int, required=True)
    s.add_argument('--key', help='sign the input here: a JSON file with the key of an ordinary P2WPKH output')
    s.add_argument('--prev', help='the transaction that paid the key, as hex: its output is checked, and the consensus library runs')
    s = l.add_parser('spend'); s.add_argument('file'); s.add_argument('--funding', required=True)
    s.add_argument('--to', required=True); s.add_argument('--fee', type=int, required=True)
    s.add_argument('--solver'); s.add_argument('--python', action='store_true')
    s.add_argument('--force', action='store_true', help=argparse.SUPPRESS)
    s = l.add_parser('rate'); s.add_argument('--solver', help='the solver\'s rates instead of Python\'s')
    s = l.add_parser('demo'); s.add_argument('--D', type=int, nargs='+', default=[58])
    s.add_argument('--level', default='124')
    s.add_argument('--shared', action='store_true')
    s.add_argument('--solver'); s.add_argument('--python', action='store_true')
    a = p.parse_args(argv)
    table = {('count', None): cmd_count, ('check-mainnet', None): cmd_check_mainnet,
             ('p2wsh', 'new'): cmd_p2wsh_new, ('p2wsh', 'spend'): cmd_p2wsh_spend, ('p2wsh', 'demo'): cmd_p2wsh_demo,
             ('legacy', 'new'): cmd_legacy_new, ('legacy', 'fundtx'): cmd_legacy_fundtx, ('legacy', 'spend'): cmd_legacy_spend,
             ('legacy', 'demo'): cmd_legacy_demo, ('legacy', 'rate'): cmd_legacy_rate}
    return table[(a.cmd, getattr(a, 'sub', None))](a)
