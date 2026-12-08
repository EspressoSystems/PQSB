"""Reads "SCHED SIZES" lines; prints "SCHED SIZES N" with N the most commitments that fit 201 operations (at most 127)."""
import sys
from ilock import events, script_of
from qsb2.script import count_ops
seen = {}
for line in sys.stdin:
    sched, sizes = line.split(); h = events(sched, sizes)[2]
    key = (h, ''.join(sorted(c for c in sched if c != 'l')), sizes.replace('4', '3'))
    if key not in seen:
        ops = count_ops(script_of([bytes(20)] * 60, bytes(33), (59,) * h, sched, sizes))
        seen[key] = min(127, 60 + 2 * (201 - ops))
    print(sched, sizes, seen[key])
