# Near 87: `AlBllCllllf 224`, 113 commitments, cap 2

Run at lengths [56, 59, 59, 59, 59, 59, 59, 59]; the level's lengths are [55, 59, 59, 59, 59, 59, 59, 59]. CPU solver `search_shani_cpu`, 4 threads. Test locks from the public labels 'tagfirst-levels run near87 K': never funded.

| spend | tries | in the solver | arrangements left | library | one satoshi less | relay | items | vB |
|---|---|---|---|---|---|---|---|---|
| 0 | 29,360,128, 2^24.81 | 0.5 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 1 | 42,991,616, 2^25.36 | 0.7 s | 2 | accepted | refused | hold | 44 | 1,179 |
| 2 | 51,380,224, 2^25.61 | 0.8 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 3 | 13,631,488, 2^23.70 | 0.2 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 4 | 76,546,048, 2^26.19 | 1.2 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 5 | 110,100,480, 2^26.71 | 1.8 s | 1 | accepted | refused | hold | 44 | 1,180 |
| 6 | 232,783,872, 2^27.79 | 4.0 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 7 | 408,944,640, 2^28.61 | 7.2 s | 1 | accepted | refused | hold | 44 | 1,179 |
| 8 | 574,619,648, 2^29.10 | 9.2 s | 2 | accepted | refused | hold | 44 | 1,180 |
| 9 | 131,072,000, 2^26.97 | 2.3 s | 1 | accepted | refused | hold | 44 | 1,179 |

**[measured]** 10 spends, 1,671,430,144 tries in 27.8 s in the solver: 60.1 million tries a second. Mean tries 2^27.32 against 2^26.99 expected at these lengths [computed]. All as expected: yes.

**[extrapolated]** At the level's lengths, 2^34.99 expected tries [computed]: 568 s on this CPU at the measured rate; on an RTX 5090 7.7 s and on a MacBook M3's GPU 573 s at the estimated rates [estimated] of levels/README.md. Size at the level's lengths: about 1,179 vB [computed from these spends].
