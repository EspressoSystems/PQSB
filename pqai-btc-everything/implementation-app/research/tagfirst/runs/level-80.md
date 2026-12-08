# Level 80: `AllBlClllllf 424`, 82 commitments, cap 6

Run at lengths [57, 59, 59, 59, 59, 59, 59, 59, 59]; the level's lengths are [56, 59, 59, 59, 59, 59, 59, 59, 59]. CPU solver `search_shani_cpu`, 4 threads. Test locks from the public labels 'tagfirst-levels run 80 K': never funded.

| spend | tries | in the solver | arrangements left | library | one satoshi less | relay | items | vB |
|---|---|---|---|---|---|---|---|---|
| 0 | 3,932,160, 2^21.91 | 0.1 s | 3 | accepted | refused | hold | 49 | 1,065 |
| 1 | 21,495,808, 2^24.36 | 0.4 s | 4 | accepted | refused | hold | 49 | 1,065 |
| 2 | 1,835,008, 2^20.81 | 0.0 s | 4 | accepted | refused | hold | 49 | 1,065 |
| 3 | 8,388,608, 2^23.00 | 0.2 s | 1 | accepted | refused | hold | 49 | 1,065 |
| 4 | 4,718,592, 2^22.17 | 0.1 s | 4 | accepted | refused | hold | 49 | 1,065 |
| 5 | 12,582,912, 2^23.58 | 0.2 s | 2 | accepted | refused | hold | 49 | 1,065 |
| 6 | 51,642,368, 2^25.62 | 0.9 s | 4 | accepted | refused | hold | 49 | 1,065 |
| 7 | 14,680,064, 2^23.81 | 0.3 s | 3 | accepted | refused | hold | 49 | 1,065 |
| 8 | 7,864,320, 2^22.91 | 0.2 s | 3 | accepted | refused | hold | 49 | 1,065 |
| 9 | 8,388,608, 2^23.00 | 0.2 s | 3 | accepted | refused | hold | 49 | 1,065 |

**[measured]** 10 spends, 135,528,448 tries in 2.8 s in the solver: 49.3 million tries a second. Mean tries 2^23.69 against 2^24.49 expected at these lengths [computed]. All as expected: yes.

**[extrapolated]** At the level's lengths, 2^32.49 expected tries [computed]: 122 s on this CPU at the measured rate; on an RTX 5090 1.5 s and on a MacBook M3's GPU 114 s at the estimated rates [estimated] of levels/README.md. Size at the level's lengths: about 1,065 vB [computed from these spends].
