# Near 64: `AllBlCllllf 422`, 113 commitments, cap 1

Run at lengths [58, 59, 59, 59, 59, 59, 59, 59]; the level's lengths are [58, 59, 59, 59, 59, 59, 59, 59]. CPU solver `search_shani_cpu`, 4 threads. Test locks from the public labels 'tagfirst-levels run near64 K': never funded.

| spend | tries | in the solver | arrangements left | library | one satoshi less | relay | items | vB |
|---|---|---|---|---|---|---|---|---|
| 0 | 4,096, 2^12.00 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 1 | 16,384, 2^14.00 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 2 | 16,384, 2^14.00 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 3 | 45,056, 2^15.46 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 4 | 4,096, 2^12.00 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 5 | 28,672, 2^14.81 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 6 | 12,288, 2^13.58 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 7 | 20,480, 2^14.32 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 8 | 8,192, 2^13.00 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 9 | 4,096, 2^12.00 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |

**[measured]** 10 spends, 159,744 tries in 4.5 s of wall time (the searches were too short for the solver's clock): 0.0 million tries a second. Mean tries 2^13.96 against 2^11.46 expected at these lengths [computed]. All as expected: yes.

**[extrapolated]** At the level's lengths, 2^11.46 expected tries [computed]: 0 s on this CPU at the measured rate; on an RTX 5090 0.0 s and on a MacBook M3's GPU 0 s at the estimated rates [estimated] of levels/README.md. Size at the level's lengths: about 1,180 vB [computed from these spends].
