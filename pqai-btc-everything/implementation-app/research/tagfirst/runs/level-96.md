# Level 96: `AllBlCllllf 422`, 113 commitments, cap 1

Run at lengths [56, 59, 59, 59, 59, 59, 59, 59]; the level's lengths are [54, 59, 59, 59, 59, 59, 59, 59]. CPU solver `search_shani_cpu`, 4 threads. Test locks from the public labels 'tagfirst-levels run 96 K': never funded.

| spend | tries | in the solver | arrangements left | library | one satoshi less | relay | items | vB |
|---|---|---|---|---|---|---|---|---|
| 0 | 50,331,648, 2^25.58 | 0.8 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 1 | 38,797,312, 2^25.21 | 0.6 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 2 | 128,974,848, 2^26.94 | 2.0 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 3 | 54,525,952, 2^25.70 | 0.9 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 4 | 457,179,136, 2^28.77 | 7.2 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 5 | 246,415,360, 2^27.88 | 3.9 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 6 | 1,003,487,232, 2^29.90 | 15.5 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 7 | 285,212,672, 2^28.09 | 4.4 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 8 | 7,340,032, 2^22.81 | 0.1 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 9 | 22,020,096, 2^24.39 | 0.3 s | 1 | accepted | refused | hold | 44 | 1,179 |

**[measured]** 10 spends, 2,294,284,288 tries in 35.8 s in the solver: 64.2 million tries a second. Mean tries 2^27.77 against 2^27.46 expected at these lengths [computed]. All as expected: yes.

**[extrapolated]** At the level's lengths, 2^43.46 expected tries [computed]: 188,571 s on this CPU at the measured rate; on an RTX 5090 2,684.7 s and on a MacBook M3's GPU 199,270 s at the estimated rates [estimated] of levels/README.md. Size at the level's lengths: about 1,180 vB [computed from these spends].
