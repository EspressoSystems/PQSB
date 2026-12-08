"""Cross-check vectors for pqsb-lean/PQSB/MultiPins113.lean, from qsb2/p2wsh_tags.py.

Draws 20 orders of 8 openings from random.Random(113) and one selected order from
random.Random(7) (the first with three or more arrangements). For each it records what the
script's run, solve_tags and arrangements return, every tag triple the check accepts for the
order (with the enumeration of tagSolve, each candidate checked with run), and the accepted
pairs of an order and an aim. Then it writes the vector theorems of the section CrossCheck.

    python3 pqsb-lean/scripts/tag113_vectors.py vectors.json vectors.lean

writes the vectors as JSON and, in the second file, the body of section CrossCheck in
MultiPins113.lean (it reproduces that section exactly). Add --brute K to compare the tag search with all 113^3 triples on the
first K vectors (slow).
"""
import json, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'pqai-btc-everything', 'implementation-app'))
from qsb2 import p2wsh_tags as T
S, J, N = 'AllBlCllllf', '422', 113


def pairs(opens, tags):
    """All (order, aim) the script accepts: arrangements() with the pairs kept."""
    ev, cp, h, last, inner = T._prep(S, J)
    out = []
    def go(i, pool, order, aim, trank, w):
        if i == len(ev): out.append((list(order), [aim[g] for g in range(3)])); return
        typ, g, j, above, p = ev[i]
        if typ == 'T':
            for t in tags:
                if t in aim.values() or t not in pool: continue
                p2 = list(pool); r = p2.index(t); p2.remove(t)
                go(i + 1, p2, order, {**aim, g: t}, {**trank, g: (r, above)}, w)
            return
        for o in opens:
            if o in order or o not in pool: continue
            w2 = list(w); w2[p] = pool.index(o) + above
            if typ == 'l' and i == last[g]:
                r, ab = trank[g]
                if T.join(J[g], [w2[q] for q in cp[g]]) - ab != r: continue
            p2 = list(pool); p2.remove(o)
            go(i + 1, p2, order + [o], aim, trank, w2)
    go(0, list(range(N)), [], {}, {}, [None] * 8)
    return out

def nidx(R, x): return x - sum(1 for r in R if r < x)
def below(R, x): return sum(1 for r in R if r < x)
def absd(a, b): return abs(a - b)

def pre1(a, b0):
    return any(b0 + 3 + nidx([a[0], b0], a[1]) + 1
               == max(a[6] - (below([a[5], a[4], a[3], a[2], a[1], a[0], b0], a[6]) + d), 0)
               + nidx([b0], a[0]) + 2 for d in range(3))

def pre2(a, b0, b1):
    return any(nidx([a[1], a[0], b0], b1) + 3
               == absd(max(a[5] - (below([a[4], a[3], a[2], b1, a[1], a[0], b0], a[5]) + d), 0) + 1,
                       nidx([b1, a[1], a[0], b0], a[2]) + 2) for d in range(2))

def all_tags(a):
    """The enumeration of tagSolve (MultiPins113.lean): b0, then b1, then b2 over range(N), pruned
    by pins 1 and 2 with the later tags left out; each candidate is checked with run()."""
    found = []
    for b0 in range(N):
        if not pre1(a, b0): continue
        for b1 in range(N):
            if not pre2(a, b0, b1): continue
            for b2 in range(N):
                got = T.run(N, S, J, a, {0: b0, 1: b1, 2: b2})
                if got and got[1]: found.append((b0, b1, b2))
    return found

def brute(a):
    out = []
    for b0 in range(N):
        for b1 in range(N):
            for b2 in range(N):
                got = T.run(N, S, J, a, {0: b0, 1: b1, 2: b2})
                if got and got[1]: out.append((b0, b1, b2))
    return out


def fin(xs):
    return '![' + ', '.join(map(str, xs)) + ']'


SELECTED = '\nSelected: the first draw from `random.Random(7)` with three or more arrangements.'

NO_TAGS = '''/-- Vector {i}: `solve_tags` finds no tags.{sel} -/
def {n} : Fin 8 → Fin 113 := {es}

theorem {n}_run : tagPoolRun (List.finRange 113) {n} {probe} = none := by
  decide +kernel

theorem {n}_tags : univ.filter (fun g => TagAccepts 113 {n} g) = ∅ :=
  tagAccepts_filter_of_solve [] (by decide +kernel) (by simp)
'''

PAIR = '''  have p{k} : IsTagArrangement 113 (univ.image {n}) (univ.image {n}Tags)
      {order} {aim} :=
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩'''

TAGS = '''/-- Vector {i}: tags `{tt}`, {c} arrangement{pl}, witness numbers
`{tw}`.{sel} -/
def {n} : Fin 8 → Fin 113 := {es}

/-- The tags of vector {i}. -/
def {n}Tags : Fin 3 → Fin 113 := {ts}

theorem {n}_run :
    (tagPoolRun (List.finRange 113) {n} {n}Tags).map (fun r => List.ofFn r.1)
      = some {w} := by decide +kernel

theorem {n}_accepts : TagAccepts 113 {n} {n}Tags := by decide +kernel

theorem {n}_tags : univ.filter (fun g => TagAccepts 113 {n} g) = {{{n}Tags}} :=
  tagAccepts_filter_of_solve [{n}Tags] (by decide +kernel) (by simpa using {n}_accepts)

theorem {n}_count :
    tagArrangementCount 113 (univ.image {n}) (univ.image {n}Tags) = {c} := by
{haves}
  refine tagArrangementCount_eq_of_search {el} {tl}
    [{plist}]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
{last}
'''


def lean(vs):
    """The vector theorems of section CrossCheck of MultiPins113.lean."""
    out = []
    for i, v in enumerate(vs, 1):
        n, e = f'tagVec{i:02d}', v['entries']
        sel = SELECTED if v.get('selected') else ''
        if v['tags'] is None:
            out.append(NO_TAGS.format(i=i, n=n, sel=sel, es=fin(e), probe=fin(v['probe'])))
            continue
        t, w, c, ps = v['tags'], v['w'], v['arrangements'], v['pairs']
        assert len(v['all_tags']) == 1 and list(v['all_tags'][0]) == t and len(ps) == c
        haves = '\n'.join(PAIR.format(k=k, n=n, order=fin(o), aim=fin(a))
                          for k, (o, a) in enumerate(ps, 1))
        last = ('  subst hp\n  exact p1' if len(ps) == 1 else
                f"  rcases hp with {' | '.join(['rfl'] * len(ps))} <;> assumption")
        plist = ',\n    '.join(f'({fin(o)}, {fin(a)})' for o, a in ps)
        out.append(TAGS.format(i=i, n=n, sel=sel, es=fin(e), ts=fin(t), tt=tuple(t), tw=tuple(w),
                               w=list(w), c=c, pl='s' if c > 1 else '', haves=haves, el=list(e),
                               tl=list(t), plist=plist, last=last))
    return '\n'.join(out)


def record(e):
    """What the script returns for the order e."""
    v = {'entries': list(e), 'all_tags': all_tags(e)}
    got = T.solve_tags(N, S, J, e)
    if got:
        tags, w = got
        ts = [tags[0], tags[1], tags[2]]
        rw, ok = T.run(N, S, J, e, tags)
        assert ok and rw == w
        cnt = T.arrangements(N, S, J, list(e), ts)
        ps = pairs(list(e), ts)
        assert len(ps) == cnt, (len(ps), cnt)
        assert tuple(ts) in v['all_tags']
        v.update(tags=ts, w=w, arrangements=cnt, pairs=ps)
    else:
        assert v['all_tags'] == []
        probe = [x for x in range(N) if x not in e][:3]
        got = T.run(N, S, J, e, dict(enumerate(probe)))
        assert not (got and got[1])
        v.update(tags=None, w=None, arrangements=0, pairs=[], probe=probe)
    return v


def main(args):
    rng = random.Random(113)
    vecs = [record(tuple(rng.sample(range(N), 8))) for _ in range(20)]
    rng = random.Random(7)
    while True:
        v = record(tuple(rng.sample(range(N), 8)))
        if v['arrangements'] >= 3:
            v['selected'] = 'many'
            vecs.append(v)
            break
    print('arrangement counts:', [v['arrangements'] for v in vecs])
    print('consistent tag triples per order:', [len(v['all_tags']) for v in vecs])
    if '--brute' in args:
        k = int(args[args.index('--brute') + 1])
        for v in vecs[:k]:
            assert [tuple(x) for x in v['all_tags']] == brute(v['entries']), v['entries']
        print('brute force agrees on', k, 'vectors')
    json.dump(vecs, open(args[0], 'w'), indent=1)
    open(args[1], 'w').write(lean(vecs))


if __name__ == '__main__':
    main(sys.argv[1:])
