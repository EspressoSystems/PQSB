"""The tag-first lock with interleaved groups, built and judged by Bitcoin Core's consensus library.
  python3 irun.py check SCHED SIZES N CAP        a whole lock at test lengths, then every order and aim on a small pool
  python3 irun.py real SCHED SIZES N CAP FIRST RUNS   spends with the first position at FIRST bytes, by the CPU solver
A candidate: no proof. CAP is the most arrangements a published spend may leave."""
import hashlib, itertools, math, os, random, sys
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'); sys.path.insert(0, ROOT)
from qsb2 import ecc, model, p2wsh, predicate as pr
from qsb2.script import encode_num, count_ops, separators_after, hash160
from ilock import events, script_of, run, new_tx, library, AMOUNT, Tx, Input
from isolve import solve_tags, count_forge

class ILock(p2wsh.Lock):
    def __init__(self, scalars, key, limits, sched, sizes, cutoff):
        self.sched, self.sizes, self.cutoff = sched, sizes, cutoff
        super().__init__(scalars, key, limits)
        self.tags = [hashlib.sha256(o).digest() for o in self.openings]
    @classmethod
    def generate(cls, limits, n, sched, sizes, cutoff):
        base = p2wsh.Lock.generate(limits, n); return cls(base.s, base.key, limits, sched, sizes, cutoff)
    def build(self):
        self.script = script_of(self.coms, self.pub, self.D, self.sched, self.sizes)
        self.codes = [0] + separators_after(self.script); assert len(self.codes) == self.h + 1
    def plan(self, e):
        got = solve_tags(self.n, self.sched, self.sizes, e)
        if not got: return None
        tags, w = got
        return tags, w, count_forge(self.n, self.sched, self.sizes, list(e), list(tags.values()), self.cutoff)
    def assign(self, cand):
        out = []
        def go(i):
            if i == self.h:
                got = self.plan(tuple(j for j, _ in out)); return bool(got) and got[2] <= self.cutoff
            for j, e in cand[i]:
                if all(j != x for x, _ in out):
                    out.append((j, e))
                    if go(i + 1): return True
                    out.pop()
            return False
        return list(out) if go(0) else None
    def try_tx(self, tx, amount):
        dig = {}
        def D(i):
            if i not in dig: dig[i] = tx.bip143_digest(0, self.script[self.codes[i]:], amount)
            return dig[i]
        cand = [None] * self.h
        for i in sorted(range(self.h), key=lambda i: self.D[i]):
            cand[i] = self.matches(D(i + 1), D(i), self.D[i])
            if not cand[i]: return None
        return self.assign(cand)
    def witness(self, tx, amount, sol):
        dig = self.digests(tx, amount); e = tuple(j for j, _ in sol)
        tags, w, self.left = self.plan(e)
        if self.left > self.cutoff: raise ValueError('over the cutoff')
        gl = []
        for i, (j, sg) in enumerate(sol):
            T, A, B = pr.items(dig[i + 1], dig[i], self.s[j], sg)
            gl.append([T, A, self.openings[j], B, encode_num(w[i])])
        last = ecc.der(*ecc.sign(self.key, dig[-1]))
        return [last] + [self.tags[tags[g]] for g in sorted(tags)] + [x for g in reversed(gl) for x in g] + [self.script]

def picks_test(n, sched, sizes, seed):
    """Every order of one spend's openings, with every way to aim the groups at the spend's tags."""
    rng = random.Random(seed); tx = new_tx(); ev, cp, h = events(sched, sizes); gs = sorted(cp)
    openings = [ecc.der(pr.r, rng.randrange(1 << 250, 1 << 254)) for _ in range(n)]
    tag_of = [hashlib.sha256(o).digest() for o in openings]
    script = script_of([hash160(o) for o in openings], bytes(33), (59,) * h, sched, sizes, gates=False)
    while True:
        entries = tuple(rng.sample(range(n), h)); got = solve_tags(n, sched, sizes, entries)
        if got: break
    tags = [got[0][g] for g in gs]; tried = agree = accepted = unplaced = 0
    for order in itertools.permutations(entries):
        for aim in itertools.permutations(tags):
            p = run(n, sched, sizes, order, dict(zip(gs, aim)))
            if p is None: unplaced += 1; continue
            w, ok = p
            wit = [tag_of[t] for t in aim] + [x for i in reversed(range(h)) for x in (openings[order[i]], encode_num(w[i]))] + [script]
            real = library(script, tx, wit); tried += 1; agree += real == ok; accepted += real
    return tried, agree, accepted, unplaced, count_forge(n, sched, sizes, list(entries), tags, 10**6)

def vsize(tx, wit):
    t = Tx(2, tx.locktime); t.inputs.append(Input(tx.inputs[0].txid, 0, tx.inputs[0].sequence, witness=wit)); t.outputs = tx.outputs
    raw = len(t.serialize()); t2 = Tx(2, tx.locktime); t2.inputs.append(Input(tx.inputs[0].txid, 0, tx.inputs[0].sequence)); t2.outputs = tx.outputs
    base = len(t2.serialize()); return raw, math.ceil((3 * base + raw) / 4)

if __name__ == '__main__':
    mode, sched, sizes, N, cap = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]); h = events(sched, sizes)[2]
    if mode == 'check':
        lock = ILock.generate((59,) * h, N, sched, sizes, cap)
        print(f'{sched} {sizes}: {h} positions, {N} commitments, {len(lock.script):,} bytes, {count_ops(lock.script)} operations')
        tx = new_tx(); sol, tries = lock.search(tx, AMOUNT); wit = lock.witness(tx, AMOUNT, sol)
        bad = new_tx(98_999); bad.locktime = tx.locktime; bad.inputs[0].sequence = tx.inputs[0].sequence
        raw, vb = vsize(tx, wit)
        print(f'whole lock at test lengths: {tries} tries; {len(wit) - 1} witness items; library {library(lock.script, tx, wit)}; one satoshi less {library(lock.script, bad, wit)}; '
              f'relay rules {model.p2wsh_relay_rules(wit) or "hold"}; arrangements left {lock.left}; {raw:,} bytes, {vb:,} vB')
        small, m = sched.replace("f", ""), 8
        while events(small, sizes)[2] > m: raise SystemExit('the small test wants at most eight positions without the free lookups')
        for seed in ((3, 4) if events(small, sizes)[2] < 8 else (3,)):
            tried, agree, acc, unplaced, count = picks_test(16, small, sizes, seed)
            print(f'forger orders, pool of 16, {small} {sizes}: {tried:,} witnesses, library and model agree on {agree:,}; accepted {acc}, the count says {count}; '
                  f'{unplaced:,} more have an entry gone from the pool', flush=True)
    else:
        from qsb2 import solver
        first, runs = int(sys.argv[6]), int(sys.argv[7]); tot = []; bad_runs = 0
        binary = os.path.join(ROOT, 'solver', 'search_shani_cpu')
        if not os.path.exists(binary): binary = os.path.join(ROOT, 'solver', 'search_cpu')
        for k in range(runs):
            lock = ILock.generate((first,) + (59,) * (h - 1), N, sched, sizes, cap)
            tx = new_tx(); sol, tries, secs = solver.search(lock, tx, AMOUNT, binary)
            wit = lock.witness(tx, AMOUNT, sol)
            bad = new_tx(98_999); bad.locktime = tx.locktime; bad.inputs[0].sequence = tx.inputs[0].sequence
            ok = library(lock.script, tx, wit) and not library(lock.script, bad, wit) and lock.left <= cap and not model.p2wsh_relay_rules(wit)
            bad_runs += not ok; tot.append(tries); print(f'  {tries:,} tries, {secs:.0f} s; arrangements left {lock.left}; as expected: {ok}', flush=True)
        print(f'{len(tot)} spends, first position at {first} bytes: all as expected: {"yes" if not bad_runs else "NO"}; mean 2^{math.log2(sum(tot) / len(tot)):.2f}')
