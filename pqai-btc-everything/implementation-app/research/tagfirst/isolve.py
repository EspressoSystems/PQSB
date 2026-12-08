"""The signer's tag search and the forger's count for ilock.py, event by event, as count.cc does them."""
from ilock import events, join

def _prep(sched, sizes):
    ev, cp, h = events(sched, sizes)
    last = {g: max(i for i, e in enumerate(ev) if e[0] == 'l' and e[1] == g) for g in cp}
    tev = {g: next(i for i, e in enumerate(ev) if e[0] == 'T' and e[1] == g) for g in cp}
    inner = {g: not any(ev[k][0] == 'T' for k in range(tev[g] + 1, last[g])) for g in cp}
    return ev, cp, h, last, tev, inner

def solve_tags(n, sched, sizes, by_pos):
    """The signer: (tags by group, witness numbers by position) or None."""
    ev, cp, h, last, tev, inner = _prep(sched, sizes); opens = set(by_pos)
    def go(i, pool, trank, w, tags):
        if i == len(ev): return tags, w
        typ, g, j, above, p = ev[i]
        if typ == 'T':
            if inner[g]:
                cands = []; pp = list(pool); r0, oo, ab = {}, {}, {}
                for k in range(i + 1, last[g] + 1):
                    t2, g2, j2, a2, p2 = ev[k]; o = by_pos[p2]
                    if o not in pp: return None
                    if t2 == 'l': r0[j2] = pp.index(o); oo[j2] = o; ab[j2] = a2
                    pp.remove(o)
                m = len(cp[g])
                for mask in range(1 << m):
                    R = join(sizes[g], [r0[q] - (mask >> q & 1) + ab[q] for q in range(m)]) - above
                    if 0 <= R < len(pool):
                        t = pool[R]
                        if t not in opens and all((t < oo[q]) == bool(mask >> q & 1) for q in range(m)): cands.append(t)
            else: cands = [t for t in pool if t not in opens]
            for t in cands:
                p2 = list(pool); r = p2.index(t); p2.remove(t)
                got = go(i + 1, p2, {**trank, g: (r, above)}, w, {**tags, g: t})
                if got: return got
            return None
        o = by_pos[p]
        if o not in pool: return None
        w2 = list(w); w2[p] = pool.index(o) + above; p2 = list(pool); p2.remove(o)
        if typ == 'l' and i == last[g]:
            r, ab = trank[g]
            if join(sizes[g], [w2[q] for q in cp[g]]) - ab != r: return None
        return go(i + 1, p2, trank, w2, tags)
    return go(0, list(range(n)), {}, [None] * h, {})

def count_forge(n, sched, sizes, opens, tags, cap):
    """(order of openings, tags) pairs the script accepts with these openings and tags, up to cap + 1."""
    ev, cp, h, last, tev, inner = _prep(sched, sizes); found = 0
    def go(i, pool, usedo, usedt, trank, w):
        nonlocal found
        if found > cap: return
        if i == len(ev): found += 1; return
        typ, g, j, above, p = ev[i]
        if typ == 'T':
            for t in tags:
                if t in usedt or t not in pool: continue
                p2 = list(pool); r = p2.index(t); p2.remove(t)
                go(i + 1, p2, usedo, usedt | {t}, {**trank, g: (r, above)}, w)
            return
        for o in opens:
            if o in usedo or o not in pool: continue
            w2 = list(w); w2[p] = pool.index(o) + above
            if typ == 'l' and i == last[g]:
                r, ab = trank[g]
                if join(sizes[g], [w2[q] for q in cp[g]]) - ab != r: continue
            p2 = list(pool); p2.remove(o)
            go(i + 1, p2, usedo | {o}, usedt, trank, w2)
    go(0, list(range(n)), frozenset(), frozenset(), {}, [None] * h)
    return found
