# Level 104: `AllBlCllllf 422`, 113 commitments, cap 1

Run at lengths [56, 59, 59, 59, 59, 59, 59, 59]; the level's lengths are [53, 59, 59, 59, 59, 59, 59, 59]. CPU solver `search_shani_cpu`, 4 threads. Test locks from the public labels 'tagfirst-levels run 104 K': never funded.

| spend | tries | in the solver | arrangements left | library | one satoshi less | relay | items | vB |
|---|---|---|---|---|---|---|---|---|
| 0 | 46,137,344, 2^25.46 | 0.8 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 1 | 5,242,880, 2^22.32 | 0.1 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 2 | 514,850,816, 2^28.94 | 8.1 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 3 | 14,680,064, 2^23.81 | 0.2 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 4 | 253,755,392, 2^27.92 | 4.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 5 | 401,604,608, 2^28.58 | 6.4 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 6 | 148,897,792, 2^27.15 | 2.5 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 7 | 39,845,888, 2^25.25 | 0.7 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 8 | 170,917,888, 2^27.35 | 3.0 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 9 | 426,770,432, 2^28.67 | 6.8 s | 1 | accepted | refused | hold | 44 | 1,179 |

**[measured]** 10 spends, 2,022,703,104 tries in 32.5 s in the solver: 62.3 million tries a second. Mean tries 2^27.59 against 2^27.46 expected at these lengths [computed]. All as expected: yes.

**[extrapolated]** At the level's lengths, 2^51.46 expected tries [computed]: 49,701,522 s on this CPU at the measured rate; on an RTX 5090 688,939.8 s and on a MacBook M3's GPU 51,136,425 s at the estimated rates [estimated] of levels/README.md. Size at the level's lengths: about 1,180 vB [computed from these spends].
