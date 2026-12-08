# Lean's count of arrangements against isolve.count_forge

`cd gate-proof/check && python3 tagfirst_check.py --levels`, part 2. For each schedule without its free lookup, on a
pool of 16: the first 400 spends that `count.cc` draws with seed 7. For each spend with tags, Lean's
`tarrangements` (run by Lean's interpreter, so **[computed]**, not proved) against `isolve.count_forge`; then the
histogram of Lean's counts against `count.cc`'s own, capped at 40. Took 38 min 42 s on this CPU.

| schedule | spends with tags | without | Lean and count_forge agree | counts | histogram is count.cc's |
|---|---|---|---|---|---|
| `AlBllCllll 232` (README) | 11 | 389 | 11 of 11 | 2, 4, 6, 7, 9, 12, 18, 21, 28, 33 | yes |
| `AllBllCllll 324` (README) | 12 | 388 | 12 of 12 | 26, 33, 36, 58, 66, 81, 83, 87, 93, 107, 121, 122 | yes |
| `AllBlClllll 424` (levels 64 to 93, 100) | 17 | 383 | 17 of 17 | 20, 30, 35, 37, 39, 45, 50, 53, 59, 67, 70, 76, 82, 117, 118, 176 | yes |
| `AllBlCllll 422` (levels 79, 87, 96, 104) | 16 | 384 | 16 of 16 | 1, 2, 3, 4, 5, 6, 8, 13, 17, 21, 22, 41 | yes |
| `AlBllCllll 224` (level 95) | 27 | 373 | 27 of 27 | 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 19, 22, 23, 26, 30, 36, 38 | yes |

Counts are the distinct values. All checks passed, part 1 included (the 30 scripts of the README layouts and the
levels, real lengths and every gate at 59: same bytes, `ok`, the parser).

The two README rows are the same as `research/tagfirst/README.md` gives. A pool of 16 is far smaller than the real
pools (82 commitments for nine positions, 113 for eight), so these are a check that Lean, `count_forge` and `count.cc` count the same thing,
not a measure of the share; the share is in `../levels/levels.md`.
