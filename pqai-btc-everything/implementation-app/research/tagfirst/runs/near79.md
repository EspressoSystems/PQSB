# Near 79: `AlBllCllllf 224`, 113 commitments, cap 2

Run at lengths [56, 59, 59, 59, 59, 59, 59, 59]; the level's lengths are [56, 59, 59, 59, 59, 59, 59, 59]. CPU solver `search_shani_cpu`, 4 threads. Test locks from the public labels 'tagfirst-levels run near79 K': never funded.

| spend | tries | in the solver | arrangements left | library | one satoshi less | relay | items | vB |
|---|---|---|---|---|---|---|---|---|
| 0 | 88,080,384, 2^26.39 | 1.4 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 1 | 28,311,552, 2^24.75 | 0.4 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 2 | 162,529,280, 2^27.28 | 2.7 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 3 | 318,767,104, 2^28.25 | 5.1 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 4 | 24,117,248, 2^24.52 | 0.4 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 5 | 66,060,288, 2^25.98 | 1.0 s | 2 | accepted | refused | hold | 44 | 1,179 |
| 6 | 99,614,720, 2^26.57 | 1.7 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 7 | 76,546,048, 2^26.19 | 1.2 s | 2 | accepted | refused | hold | 44 | 1,179 |
| 8 | 83,886,080, 2^26.32 | 1.3 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 9 | 228,589,568, 2^27.77 | 3.5 s | 1 | accepted | refused | hold | 44 | 1,179 |

**[measured]** 10 spends, 1,176,502,272 tries in 18.7 s in the solver: 62.9 million tries a second. Mean tries 2^26.81 against 2^26.99 expected at these lengths [computed]. All as expected: yes.

**[extrapolated]** At the level's lengths, 2^26.99 expected tries [computed]: 2 s on this CPU at the measured rate; on an RTX 5090 0.0 s and on a MacBook M3's GPU 2 s at the estimated rates [estimated] of levels/README.md. Size at the level's lengths: about 1,179 vB [computed from these spends].
