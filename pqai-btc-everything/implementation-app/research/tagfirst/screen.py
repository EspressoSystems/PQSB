"""The screen of tag-first schedules for levels.py: every schedule with 2 to 4 groups over 7 to 10 positions, joins 2,
3 and 4, each with the most commitments that fit 201 operations (as fit.py counts them), then count.cc in three
stages of more draws on fewer schedules. Head start as rank.py has it: log2 (N)_h + log2(share kept at the cap) -
log2(cap), the best over caps 1 to 6.

    python3 screen.py OUT.tsv [--draws1 100] [--keep2 400] [--draws2 2000] [--keep3 40] [--resume]

--resume reads the stage-1 lines already in OUT.tsv, ranks them again with the exact commitments of most_commitments
(their shares as drawn), and runs stages 2 and 3 from there, appending.

Stage 1 draws --draws1 per schedule with seed 1. Stage 2 takes the --keep2 best, and the best 40 of each number of
positions, with --draws2 and seed 2. Stage 3 takes the --keep3 best, and the best 4 of each number of positions,
with 60,000 draws for 7 and 8 positions and 8,000 for 9 and 10 (seed 3), as the prompt asks. Every line of every
stage is written to OUT.tsv: stage, schedule, joins, positions, groups, commitments, draws, the histogram. Computed:
counts of simulated draws, no proof."""
import itertools, math, os, subprocess, sys
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from ilock import events, script_of                       # noqa: E402  (puts ../.. on the path)
from schedules import schedules                            # noqa: E402
from qsb2.script import count_ops                          # noqa: E402
COUNT = os.path.join(HERE, 'count')
CAPS = range(1, 7)


def ops_of(n, sched, sizes, h):
    s = script_of([bytes(20)] * n, bytes(33), (59,) * h, sched, sizes)
    return count_ops(s), len(s)


def most_commitments(sched, sizes, cache={}):
    """The most commitments that keep 201 operations and 3,600 bytes, at most 127 (count.cc's pool is a 128-bit mask).
    fit.py's rule, 60 + 2 (201 - operations at 60), is one short when the pool left is odd: the last OP_DROP is then
    shared (113 for AlBllCllllf 232, as the candidate's README builds it, where fit.py gives 112). This steps up from
    fit.py's figure while the script still fits."""
    h = events(sched, sizes)[2]
    key = (h, ''.join(sorted(c for c in sched if c != 'l')), sizes.replace('4', '3'))
    if key not in cache:
        n = min(127, 60 + 2 * (201 - ops_of(60, sched, sizes, h)[0]))
        while n < 127 and ops_of(n + 1, sched, sizes, h)[0] <= 201 and ops_of(n + 1, sched, sizes, h)[1] <= 3600: n += 1
        assert ops_of(n, sched, sizes, h)[0] <= 201
        cache[key] = n
    return cache[key]


def every_schedule():
    for h in range(7, 11):
        for k in range(2, 5):
            for ms in itertools.product((2, 3), repeat=k):
                if sum(ms) > h: continue
                for s in schedules(h, ms):
                    for kinds in itertools.product(*[('2',) if m == 2 else ('3', '4') for m in ms]):
                        yield s, ''.join(kinds), h, k


def count(job):
    sched, sizes, n, draws, seed = job
    out = subprocess.run([COUNT, sched, sizes, str(n), str(draws), str(seed), '6'], capture_output=True, text=True,
                         check=True).stdout.split()
    hist = dict((int(a), int(b)) for a, b in (x.split(':') for x in out[7:]))
    return sched, sizes, n, draws, hist


def head(n, h, draws, hist):
    """{cap: head start in bits} for the caps with a kept draw."""
    ff = sum(math.log2(n - i) for i in range(h)); out = {}
    for c in CAPS:
        k = sum(hist.get(a, 0) for a in range(1, c + 1))
        if k: out[c] = ff + math.log2(k / draws / c)
    return out


def best(row):
    sched, sizes, n, draws, hist = row
    v = head(n, events(sched, sizes)[2], draws, hist)
    return max(v.values()) if v else -1.0


def stage(pool, rows, draws_of, seed, tag, out):
    jobs = [(s, z, n, draws_of(events(s, z)[2]), seed) for s, z, n in rows]
    res = pool.map(count, jobs, chunksize=max(1, len(jobs) // 400))
    for sched, sizes, n, draws, hist in res:
        h, k = events(sched, sizes)[2], len(sizes)
        out.write('\t'.join([tag, sched, sizes, str(h), str(k), str(n), str(draws),
                             ' '.join(f'{c}:{hist.get(c, 0)}' for c in range(8))]) + '\n')
    out.flush()
    return sorted(res, key=best, reverse=True)


def keep(ranked, top, per_h):
    chosen, seen = [], set()
    def add(r):
        if (r[0], r[1]) not in seen: seen.add((r[0], r[1])); chosen.append((r[0], r[1], r[2]))
    for r in ranked[:top]: add(r)
    for h in range(7, 11):
        for r in [r for r in ranked if events(r[0], r[1])[2] == h][:per_h]: add(r)
    return chosen


def arg(name, default):
    return int(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else default


if __name__ == '__main__':
    path = sys.argv[1]
    d1, k2, d2, k3 = arg('--draws1', 100), arg('--keep2', 400), arg('--draws2', 2000), arg('--keep3', 40)
    must = [('AlBllCllllf', '232'), ('AllBllClflll', '324')]             # the README's two layouts, rescreened
    resume = '--resume' in sys.argv
    with open(path, 'a' if resume else 'w') as out, Pool(os.cpu_count()) as pool:
        if resume:
            r1 = []
            for line in open(path):
                t = line.rstrip('\n').split('\t')
                if t[0] != 's1': continue
                hist = dict((int(a), int(b)) for a, b in (x.split(':') for x in t[7].split()))
                r1.append((t[1], t[2], most_commitments(t[1], t[2]), int(t[6]), hist))
            r1.sort(key=best, reverse=True)
            print(f'{len(r1):,} schedules of stage 1, ranked again', flush=True)
        else:
            every = [(s, z, most_commitments(s, z)) for s, z, h, k in every_schedule()]
            print(f'{len(every):,} schedules', flush=True)
            r1 = stage(pool, every, lambda h: d1, 1, 's1', out)
            print('stage 1 done', flush=True)
        r2 = stage(pool, keep(r1, k2, 40), lambda h: d2, 2, 's2', out)
        print('stage 2 done', flush=True)
        third = keep(r2, k3, 4)
        for s, z in must:
            if (s, z) not in {(a, b) for a, b, _ in third}: third.append((s, z, most_commitments(s, z)))
        stage(pool, third, lambda h: 60_000 if h <= 8 else 8_000, 3, 's3', out)
        print('stage 3 done', flush=True)
