"""Ranks count's output lines by head start: log2 of the falling factorial, plus log2 of the share kept at the cap,
minus log2 of the cap.  python3 rank.py FILE... [TOP]"""
import math, sys
files = [a for a in sys.argv[1:] if not a.isdigit()]; top = next((int(a) for a in sys.argv[1:] if a.isdigit()), 20)
rows = {}
for f in files:
    for line in open(f):
        t = line.split()
        if len(t) < 8: continue
        n, h, runs = int(t[2][2:]), int(t[3][2:]), int(t[4].split('=')[1]); hist = dict((int(a), int(b)) for a, b in (x.split(':') for x in t[7:]))
        key = (t[0], t[1], n)
        if key in rows and rows[key][0] >= runs: continue
        ff = sum(math.log2(n - i) for i in range(h)); caps = max(hist) - 1; by = {}
        for c in range(1, caps + 1):
            k = sum(hist.get(a, 0) for a in range(1, c + 1))
            if k: by[c] = ff + math.log2(k / runs / c)
        rows[key] = (runs, by, hist.get(1, 0) / runs)
out = sorted(((max(by.values()) if by else 0, key, runs, by, one) for key, (runs, by, one) in rows.items()), reverse=True)
for best, key, runs, by, one in out[:top]:
    print(f'{key[0]} {key[1]} N={key[2]} ({runs} draws): ' + ', '.join(f'cap {c} 2^{v:.2f}' for c, v in by.items() if c in (1, 2, 3, 5, 7)) + f'; {100 * one:.1f}% at one')
