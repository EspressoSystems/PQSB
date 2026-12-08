"""The tag-first lock for any schedule. A candidate: judged by Bitcoin Core's consensus library, no proof.

A schedule is a string of events. A, B, C check a group's tag: the group's indexes are fetched once, joined into the
tag's rank, and the tag (SHA256 of another pool entry's opening) is checked against its commitment with OP_RIPEMD160.
l is a lookup of the group whose copy is on top, f a lookup with an index of its own. Gate positions are numbered by
the order of the lookups. A size digit for each group gives its join: 2 = |w0 - w1|, 3 = w0 + w1 - w2,
4 = w0 - w1 + w2, over the witness numbers of its copies."""
import hashlib, itertools, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
from qsb2 import check
from qsb2.script import (push, num, count_ops, OP_ROLL, OP_PICK, OP_HASH160, OP_EQUALVERIFY, OP_2DROP, OP_DROP, OP_ADD,
                         OP_RIPEMD160, OP_OVER, OP_SIZE, OP_CHECKSIGVERIFY, OP_CODESEPARATOR, OP_CHECKSIG, OP_1)
from qsb2.tx import Tx, Input
OP_SUB, OP_ABS, OP_2DUP, OP_3DUP = 0x94, 0x90, 0x6e, 0x6f
GROUPS = 'ABCD'

def events(sched, sizes):
    """([type, group, copy, copies left above the pool, position], positions of each group's copies, positions)."""
    m = [2 if c == '2' else 3 for c in sizes]; st, ev, pos, copies = [], [], 0, {}
    for c in sched:
        if c in GROUPS:
            g = GROUPS.index(c); st += [(g, j) for j in range(m[g])]; ev.append(['T', g, None, len(st), None])
        elif c == 'l':
            g, j = st.pop(); ev.append(['l', g, j, len(st), pos]); copies.setdefault(g, {})[j] = pos; pos += 1
        else: ev.append(['f', None, None, len(st), pos]); pos += 1
    assert not st
    return ev, {g: [copies[g][j] for j in range(m[g])] for g in copies}, pos
def join(kind, w):
    return abs(w[0] - w[1]) if kind == '2' else w[0] + w[1] - w[2] if kind == '3' else w[0] - w[1] + w[2]

def script_of(coms, pub, limits, sched, sizes, gates=True):
    n, h = len(coms), len(limits); ev, cp, hh = events(sched, sizes); assert hh == h
    below = [('tag', g) for g in sorted(cp)]
    for i in reversed(range(h)):
        below += ([('T', i), ('A', i)] if gates else []) + [('H', i)] + ([('B', i)] if gates else []) + [('idx', i)]
    pool, top = n, 0
    depth = lambda label: top + pool + len(below) - 1 - below.index(label)
    s = bytearray()
    for j in range(n, 0, -1): s += push(coms[j - 1])
    for typ, g, j, above, p in ev:
        if typ == 'T':
            for q in cp[g]: s += num(depth(('idx', q))) + bytes([OP_ROLL]); below.remove(('idx', q)); top += 1
            s += bytes({'2': [OP_2DUP, OP_SUB, OP_ABS], '3': [OP_3DUP, OP_SUB, OP_ADD], '4': [OP_3DUP, OP_SUB, OP_SUB]}[sizes[g]]); top += 1
            s += bytes([OP_ROLL]); pool -= 1
            s += num(depth(('tag', g))) + bytes([OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY]); below.remove(('tag', g)); top -= 1
        else:
            if typ == 'f': s += num(depth(('idx', p))) + bytes([OP_ROLL]); below.remove(('idx', p)); top += 1
            s += bytes([OP_ROLL]); pool -= 1
            s += num(depth(('H', p))) + bytes([OP_PICK, OP_HASH160, OP_EQUALVERIFY]); top -= 1
    assert top == 0
    s += bytes([OP_2DROP]) * (pool // 2) + bytes([OP_DROP]) * (pool % 2)
    if not gates: return bytes(s + bytes([OP_2DROP]) * (h // 2) + bytes([OP_DROP]) * (h % 2) + bytes([OP_1]))
    for i in range(h):
        s += bytes([OP_OVER]) + num(3) + bytes([OP_PICK, OP_CHECKSIGVERIFY])
        s += num(3) + bytes([OP_PICK, OP_SIZE]) + num(limits[i]) + bytes([OP_EQUALVERIFY, OP_OVER, OP_CHECKSIGVERIFY])
        s += bytes([OP_CODESEPARATOR, OP_CHECKSIGVERIFY, OP_CHECKSIGVERIFY])
    return bytes(s + push(pub) + bytes([OP_CHECKSIG]))

def run(n, sched, sizes, by_pos, tags):
    """The script's picks for openings by position and a tag entry for each group: (witness numbers, consistent),
    or None if an entry is not in the pool when it is wanted."""
    ev, cp, h = events(sched, sizes); pool = list(range(n)); w = [None] * h; trank = {}; ok = True
    for typ, g, j, above, p in ev:
        if typ == 'T':
            if tags[g] not in pool: return None
            trank[g] = (pool.index(tags[g]), above); pool.remove(tags[g])
        else:
            if by_pos[p] not in pool: return None
            w[p] = pool.index(by_pos[p]) + above; pool.remove(by_pos[p])
            if typ == 'l' and p == cp[g][0]:                          # copy 0 is the group's last lookup
                r, ab = trank[g]; ok &= join(sizes[g], [w[q] for q in cp[g]]) - ab == r
    return w, ok

AMOUNT = 100_000
def new_tx(value=99_000):
    tx = Tx(2, 0); tx.inputs.append(Input('aa' * 32, 0, 0xfffffffd)); tx.outputs.append((value, b'\x00\x14' + bytes(20))); return tx
def library(script, tx, wit):
    t = Tx(2, tx.locktime); t.inputs.append(Input(tx.inputs[0].txid, 0, tx.inputs[0].sequence, witness=wit)); t.outputs = tx.outputs
    return check.consensus_output(t.serialize().hex(), b'\x00\x20' + hashlib.sha256(script).digest(), AMOUNT)

if __name__ == '__main__':
    sched, sizes, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
    ev, cp, h = events(sched, sizes)
    s = script_of([bytes(20)] * n, bytes(33), (59,) * h, sched, sizes)
    print(f'{sched} {sizes}: {h} positions, {n} commitments: {len(s):,} bytes, {count_ops(s)} operations')
