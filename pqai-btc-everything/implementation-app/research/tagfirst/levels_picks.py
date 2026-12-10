"""Every order a forger could try, for the schedules of levels/levels.json: irun.picks_test, as irun.py check runs it
for the README's layouts, on each schedule without its free lookup, on a pool of 16, with the seeds of irun.py check
(3, and 4 when the schedule has fewer than 8 positions). Every order of one spend's openings with every aim of its
tags, judged by Bitcoin Core's consensus library and by the model of ilock.run; the accepted ones against
isolve.count_forge. Openings drawn from the seed: nothing here is a lock that could be funded.

    python3 levels_picks.py      # writes runs/picks.md; minutes"""
import json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import irun                                               # noqa: E402
from ilock import events                                  # noqa: E402


def main():
    seen = []
    for d in json.load(open(os.path.join(HERE, 'levels', 'levels.json')))['levels']:
        k = (d['sched'].replace('f', ''), d['sizes'])
        if k not in seen: seen.append(k)
    w = ['# Every forger order on a pool of 16, for the schedules of the levels', '',
         '`irun.picks_test`, as `irun.py check` runs it. **[tested]** with the consensus library.', '',
         '| schedule without its free lookup | seed | witnesses | library and model agree | accepted | count_forge says | '
         'an entry gone from the pool | seconds |', '|---|---|---|---|---|---|---|---|']
    bad = 0
    for small, sizes in seen:
        h = events(small, sizes)[2]
        for seed in ((3, 4) if h < 8 else (3,)):
            t0 = time.time()
            tried, agree, acc, unplaced, count = irun.picks_test(16, small, sizes, seed)
            ok = agree == tried and acc == count
            bad += not ok
            line = (f'| `{small} {sizes}` | {seed} | {tried:,} | {agree:,} | {acc} | {count} | {unplaced:,} | '
                    f'{time.time() - t0:.0f} |')
            w.append(line); print(line, flush=True)
    w += ['', 'All agree: ' + ('yes' if not bad else 'NO')]
    open(os.path.join(HERE, 'runs', 'picks.md'), 'w').write('\n'.join(w) + '\n')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
