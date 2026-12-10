# Level 64: `AllBlClllllf 424`, 82 commitments, cap 6

Run at lengths [58, 59, 59, 59, 59, 59, 59, 59, 59]; the level's lengths are [58, 59, 59, 59, 59, 59, 59, 59, 59]. CPU solver `search_shani_cpu`, 4 threads. Test locks from the public labels 'tagfirst-levels run 64 K': never funded.

| spend | tries | in the solver | arrangements left | library | one satoshi less | relay | items | vB |
|---|---|---|---|---|---|---|---|---|
| 0 | 114,688, 2^16.81 | 0.0 s | 4 | accepted | refused | hold | 49 | 1,065 |
| 1 | 32,768, 2^15.00 | 0.0 s | 2 | accepted | refused | hold | 49 | 1,065 |
| 2 | 81,920, 2^16.32 | 0.0 s | 4 | accepted | refused | hold | 49 | 1,065 |
| 3 | 98,304, 2^16.58 | 0.0 s | 4 | accepted | refused | hold | 49 | 1,065 |
| 4 | 98,304, 2^16.58 | 0.0 s | 3 | accepted | refused | hold | 49 | 1,065 |
| 5 | 32,768, 2^15.00 | 0.0 s | 5 | accepted | refused | hold | 49 | 1,065 |
| 6 | 65,536, 2^16.00 | 0.0 s | 5 | accepted | refused | hold | 49 | 1,065 |
| 7 | 262,144, 2^18.00 | 0.0 s | 3 | accepted | refused | hold | 49 | 1,065 |
| 8 | 81,920, 2^16.32 | 0.0 s | 2 | accepted | refused | hold | 49 | 1,065 |
| 9 | 262,144, 2^18.00 | 0.0 s | 3 | accepted | refused | hold | 49 | 1,065 |

**[measured]** 10 spends, 1,130,496 tries in 6.0 s of wall time (the searches were too short for the solver's clock): 0.2 million tries a second. Mean tries 2^16.79 against 2^16.49 expected at these lengths [computed]. All as expected: yes.

**[extrapolated]** At the level's lengths, 2^16.49 expected tries [computed]: 0 s on this CPU at the measured rate; on an RTX 5090 0.0 s and on a MacBook M3's GPU 0 s at the estimated rates [estimated] of levels/README.md. Size at the level's lengths: about 1,065 vB [computed from these spends].
