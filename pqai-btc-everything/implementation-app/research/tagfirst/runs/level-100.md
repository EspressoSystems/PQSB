# Level 100: `AllBlClllllf 424`, 82 commitments, cap 6

Run at lengths [57, 59, 59, 59, 59, 59, 59, 59, 59]; the level's lengths are [54, 59, 59, 59, 59, 59, 59, 59, 59]. CPU solver `search_shani_cpu`, 4 threads. Test locks from the public labels 'tagfirst-levels run 100 K': never funded.

| spend | tries | in the solver | arrangements left | library | one satoshi less | relay | items | vB |
|---|---|---|---|---|---|---|---|---|
| 0 | 27,262,976, 2^24.70 | 0.5 s | 3 | accepted | refused | hold | 49 | 1,065 |
| 1 | 58,720,256, 2^25.81 | 1.1 s | 1 | accepted | refused | hold | 49 | 1,065 |
| 2 | 36,438,016, 2^25.12 | 0.7 s | 6 | accepted | refused | hold | 49 | 1,065 |
| 3 | 3,670,016, 2^21.81 | 0.1 s | 1 | accepted | refused | hold | 49 | 1,065 |
| 4 | 10,223,616, 2^23.29 | 0.2 s | 2 | accepted | refused | hold | 49 | 1,065 |
| 5 | 52,953,088, 2^25.66 | 1.0 s | 3 | accepted | refused | hold | 49 | 1,065 |
| 6 | 29,360,128, 2^24.81 | 0.6 s | 3 | accepted | refused | hold | 49 | 1,065 |
| 7 | 64,225,280, 2^25.94 | 1.3 s | 1 | accepted | refused | hold | 49 | 1,065 |
| 8 | 23,068,672, 2^24.46 | 0.5 s | 4 | accepted | refused | hold | 49 | 1,065 |
| 9 | 8,650,752, 2^23.04 | 0.2 s | 5 | accepted | refused | hold | 49 | 1,065 |

**[measured]** 10 spends, 314,572,800 tries in 6.1 s in the solver: 51.6 million tries a second. Mean tries 2^24.91 against 2^24.49 expected at these lengths [computed]. All as expected: yes.

**[extrapolated]** At the level's lengths, 2^48.49 expected tries [computed]: 7,646,817 s on this CPU at the measured rate; on an RTX 5090 100,598.7 s and on a MacBook M3's GPU 7,466,916 s at the estimated rates [estimated] of levels/README.md. Size at the level's lengths: about 1,065 vB [computed from these spends].
