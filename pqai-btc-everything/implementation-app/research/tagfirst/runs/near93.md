# Near 93: `AllBlClllllf 424`, 82 commitments, cap 4

Run at lengths [57, 59, 59, 59, 59, 59, 59, 59, 59]; the level's lengths are [55, 59, 59, 59, 59, 59, 59, 59, 59]. CPU solver `search_shani_cpu`, 4 threads. Test locks from the public labels 'tagfirst-levels run near93 K': never funded.

| spend | tries | in the solver | arrangements left | library | one satoshi less | relay | items | vB |
|---|---|---|---|---|---|---|---|---|
| 0 | 151,781,376, 2^27.18 | 2.9 s | 2 | accepted | refused | hold | 49 | 1,065 |
| 1 | 5,767,168, 2^22.46 | 0.2 s | 4 | accepted | refused | hold | 49 | 1,065 |
| 2 | 10,747,904, 2^23.36 | 0.2 s | 2 | accepted | refused | hold | 49 | 1,065 |
| 3 | 35,651,584, 2^25.09 | 0.7 s | 1 | accepted | refused | hold | 49 | 1,065 |
| 4 | 31,195,136, 2^24.89 | 0.6 s | 4 | accepted | refused | hold | 49 | 1,065 |
| 5 | 94,109,696, 2^26.49 | 1.8 s | 1 | accepted | refused | hold | 49 | 1,065 |
| 6 | 48,496,640, 2^25.53 | 0.9 s | 2 | accepted | refused | hold | 49 | 1,065 |
| 7 | 39,845,888, 2^25.25 | 0.8 s | 3 | accepted | refused | hold | 49 | 1,065 |
| 8 | 14,680,064, 2^23.81 | 0.3 s | 1 | accepted | refused | hold | 49 | 1,065 |
| 9 | 12,845,056, 2^23.61 | 0.2 s | 4 | accepted | refused | hold | 49 | 1,065 |

**[measured]** 10 spends, 445,120,512 tries in 8.6 s in the solver: 51.8 million tries a second. Mean tries 2^25.41 against 2^24.90 expected at these lengths [computed]. All as expected: yes.

**[extrapolated]** At the level's lengths, 2^40.90 expected tries [computed]: 39,688 s on this CPU at the measured rate; on an RTX 5090 524.5 s and on a MacBook M3's GPU 38,928 s at the estimated rates [estimated] of levels/README.md. Size at the level's lengths: about 1,065 vB [computed from these spends].
