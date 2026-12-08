# Level 95: `AlBllCllllf 224`, 113 commitments, cap 2

Run at lengths [56, 59, 59, 59, 59, 59, 59, 59]; the level's lengths are [54, 59, 59, 59, 59, 59, 59, 59]. CPU solver `search_shani_cpu`, 4 threads. Test locks from the public labels 'tagfirst-levels run 95 K': never funded.

| spend | tries | in the solver | arrangements left | library | one satoshi less | relay | items | vB |
|---|---|---|---|---|---|---|---|---|
| 0 | 120,586,240, 2^26.85 | 1.9 s | 2 | accepted | refused | hold | 44 | 1,179 |
| 1 | 95,420,416, 2^26.51 | 1.4 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 2 | 15,728,640, 2^23.91 | 0.2 s | 2 | accepted | refused | hold | 44 | 1,180 |
| 3 | 67,108,864, 2^26.00 | 1.1 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 4 | 103,809,024, 2^26.63 | 1.6 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 5 | 288,358,400, 2^28.10 | 4.4 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 6 | 235,929,600, 2^27.81 | 3.6 s | 2 | accepted | refused | hold | 44 | 1,180 |
| 7 | 26,214,400, 2^24.64 | 0.4 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 8 | 18,874,368, 2^24.17 | 0.3 s | 2 | accepted | refused | hold | 44 | 1,179 |
| 9 | 4,194,304, 2^22.00 | 0.1 s | 1 | accepted | refused | hold | 44 | 1,180 |

**[measured]** 10 spends, 976,224,256 tries in 15.0 s in the solver: 65.1 million tries a second. Mean tries 2^26.54 against 2^26.99 expected at these lengths [computed]. All as expected: yes.

**[extrapolated]** At the level's lengths, 2^42.99 expected tries [computed]: 134,386 s on this CPU at the measured rate; on an RTX 5090 1,948.1 s and on a MacBook M3's GPU 144,595 s at the estimated rates [estimated] of levels/README.md. Size at the level's lengths: about 1,179 vB [computed from these spends].
