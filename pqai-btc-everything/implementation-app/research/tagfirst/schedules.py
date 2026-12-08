"""Every tag-first schedule for h positions and k groups of two or three, with its joins: one line "SCHED SIZES" each.
  python3 schedules.py H K [f-last]     f-last: the lookups with an index of their own come after every group"""
import itertools, sys
def schedules(h, sizes, flast=False):
    k, frees = len(sizes), h - sum(sizes); out = []
    def go(s, g, stack, f):
        if g == k and not stack and f == 0: out.append(s); return
        if g < k: go(s + 'ABCD'[g], g + 1, stack + sizes[g], f)
        if stack: go(s + 'l', g, stack - 1, f)
        if f and not (flast and (g < k or stack)): go(s + 'f', g, stack, f - 1)
    go('', 0, 0, frees); return out
if __name__ == '__main__':
    h, k = int(sys.argv[1]), int(sys.argv[2]); flast = len(sys.argv) > 3
    for sizes in itertools.product((2, 3), repeat=k):
        if sum(sizes) > h: continue
        for s in schedules(h, sizes, flast):
            if 'Al' not in s and h > 0 and False: continue
            for kinds in itertools.product(*[('2',) if m == 2 else ('3', '4') for m in sizes]): print(s, ''.join(kinds))
