# Near 85: `AllBlClllllf 424`, 82 commitments, cap 4

Run at lengths [57, 59, 59, 59, 59, 59, 59, 59, 59]; the level's lengths are [56, 59, 59, 59, 59, 59, 59, 59, 59]. CPU solver `search_shani_cpu`, 4 threads. Test locks from the public labels 'tagfirst-levels run near85 K': never funded.

| spend | tries | in the solver | arrangements left | library | one satoshi less | relay | items | vB |
|---|---|---|---|---|---|---|---|---|
| 0 | 127,664,128, 2^26.93 | 2.5 s | 4 | accepted | refused | hold | 49 | 1,065 |
| 1 | 20,185,088, 2^24.27 | 0.4 s | 2 | accepted | refused | hold | 49 | 1,065 |
| 2 | 32,768,000, 2^24.97 | 0.7 s | 3 | accepted | refused | hold | 49 | 1,065 |
| 3 | 17,825,792, 2^24.09 | 0.3 s | 4 | accepted | refused | hold | 49 | 1,065 |
| 4 | 88,080,384, 2^26.39 | 1.8 s | 4 | accepted | refused | hold | 49 | 1,065 |
| 5 | 11,010,048, 2^23.39 | 0.2 s | 2 | accepted | refused | hold | 49 | 1,065 |
| 6 | 12,320,768, 2^23.55 | 0.2 s | 2 | accepted | refused | hold | 49 | 1,065 |
| 7 | 53,215,232, 2^25.67 | 1.1 s | 4 | accepted | refused | hold | 49 | 1,065 |
| 8 | 19,922,944, 2^24.25 | 0.4 s | 3 | accepted | refused | hold | 49 | 1,065 |
| 9 | 14,155,776, 2^23.75 | 0.3 s | 2 | accepted | refused | hold | 49 | 1,065 |

**[measured]** 10 spends, 397,148,160 tries in 7.9 s in the solver: 50.1 million tries a second. Mean tries 2^25.24 against 2^24.90 expected at these lengths [computed]. All as expected: yes.

**[extrapolated]** At the level's lengths, 2^32.90 expected tries [computed]: 160 s on this CPU at the measured rate; on an RTX 5090 2.0 s and on a MacBook M3's GPU 152 s at the estimated rates [estimated] of levels/README.md. Size at the level's lengths: about 1,065 vB [computed from these spends].
