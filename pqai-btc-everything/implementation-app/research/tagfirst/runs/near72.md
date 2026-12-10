# Near 72: `AllBlCllllf 422`, 113 commitments, cap 1

Run at lengths [57, 59, 59, 59, 59, 59, 59, 59]; the level's lengths are [57, 59, 59, 59, 59, 59, 59, 59]. CPU solver `search_shani_cpu`, 4 threads. Test locks from the public labels 'tagfirst-levels run near72 K': never funded.

| spend | tries | in the solver | arrangements left | library | one satoshi less | relay | items | vB |
|---|---|---|---|---|---|---|---|---|
| 0 | 655,360, 2^19.32 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 1 | 786,432, 2^19.58 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 2 | 589,824, 2^19.17 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 3 | 131,072, 2^17.00 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 4 | 786,432, 2^19.58 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 5 | 262,144, 2^18.00 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 6 | 393,216, 2^18.58 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 7 | 1,441,792, 2^20.46 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 8 | 524,288, 2^19.00 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 9 | 262,144, 2^18.00 | 0.0 s | 1 | accepted | refused | hold | 44 | 1,180 |

**[measured]** 10 spends, 5,832,704 tries in 2.9 s of wall time (the searches were too short for the solver's clock): 2.0 million tries a second. Mean tries 2^19.15 against 2^19.46 expected at these lengths [computed]. All as expected: yes.

**[extrapolated]** At the level's lengths, 2^19.46 expected tries [computed]: 0 s on this CPU at the measured rate; on an RTX 5090 0.0 s and on a MacBook M3's GPU 0 s at the estimated rates [estimated] of levels/README.md. Size at the level's lengths: about 1,180 vB [computed from these spends].
