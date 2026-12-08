| target | schedule, joins | positions | commitments | lengths of T | cap | script | witness items | vB | bound, proved form (first; second) | share kept | signer's tries | RTX 5090 | beats | fewer tries |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 64 | `AllBlClllllf 424` | 9 | 82 | 58, 8 × 59 | 6 | 2,036 bytes, 201 ops | 49 | 1,065 | 2^-68.42 (2^-68.42; 2^-86.94) | 25.1% of 8,000 | 2^16.49 | under a second | 64 (2^-64.09, 2^15.79) | no: 1.6× more |
| 72 | `AllBlClllllf 424` | 9 | 82 | 57, 8 × 59 | 6 | 2,036 bytes, 201 ops | 49 | 1,065 | 2^-76.42 (2^-76.42; 2^-94.85) | 25.1% of 8,000 | 2^24.49 | under a second | 72 (2^-72.09, 2^23.79) | no: 1.6× more |
| 77 | `AllBlClllllf 424` | 9 | 82 | 57, 8 × 59 | 2 | 2,036 bytes, 201 ops | 49 | 1,065 | 2^-78.00 (2^-78.00; 2^-94.85) | 9.0% of 8,000 | 2^25.96 | under a second | 77 (2^-77.42, 2^28.11) | 4.4× |
| 79 | `AllBlCllllf 422` | 8 | 113 | 56, 7 × 59 | 1 | 2,686 bytes, 201 ops | 44 | 1,180 | 2^-80.00 (2^-80.00; 2^-102.94) | 32.7% of 60,000 | 2^27.46 | under a second | 79 (2^-79.00, 2^29.79) | 5.0× |
| 80 | `AllBlClllllf 424` | 9 | 82 | 56, 8 × 59 | 6 | 2,036 bytes, 201 ops | 49 | 1,065 | 2^-84.42 (2^-84.42; 2^-102.76) | 25.1% of 8,000 | 2^32.49 | 1.5 s | 80 (2^-80.09, 2^31.79) | no: 1.6× more |
| 85 | `AllBlClllllf 424` | 9 | 82 | 56, 8 × 59 | 2 | 2,036 bytes, 201 ops | 49 | 1,065 | 2^-86.00 (2^-86.00; 2^-102.76) | 9.0% of 8,000 | 2^33.96 | 4.3 s | 85 (2^-85.42, 2^36.11) | 4.4× |
| 87 | `AllBlCllllf 422` | 8 | 113 | 55, 7 × 59 | 1 | 2,686 bytes, 201 ops | 44 | 1,180 | 2^-88.00 (2^-88.00; 2^-110.63) | 32.7% of 60,000 | 2^35.46 | 11 s | 87 (2^-87.00, 2^37.79) | 5.0× |
| 88 | `AllBlClllllf 424` | 9 | 82 | 55, 8 × 59 | 6 | 2,036 bytes, 201 ops | 49 | 1,065 | 2^-92.42 (2^-92.42; 2^-110.45) | 25.1% of 8,000 | 2^40.49 | 6.5 min | 88 (2^-88.09, 2^39.79) | no: 1.6× more |
| 93 | `AllBlClllllf 424` | 9 | 82 | 55, 8 × 59 | 2 | 2,036 bytes, 201 ops | 49 | 1,065 | 2^-94.00 (2^-94.00; 2^-110.45) | 9.0% of 8,000 | 2^41.96 | 18 min | 93 (2^-93.42, 2^44.11) | 4.4× |
| 95 | `AlBllCllllf 224` | 8 | 113 | 54, 7 × 59 | 2 | 2,686 bytes, 201 ops | 44 | 1,179 | 2^-95.00 (2^-95.00; 2^-118.37) | 45.3% of 60,000 | 2^42.99 | 32 min | 95 (2^-95.00, 2^45.79) | 7.0× |
| 96 | `AllBlCllllf 422` | 8 | 113 | 54, 7 × 59 | 1 | 2,686 bytes, 201 ops | 44 | 1,180 | 2^-96.00 (2^-96.00; 2^-118.37) | 32.7% of 60,000 | 2^43.46 | 45 min | - | - |
| 100 | `AllBlClllllf 424` | 9 | 82 | 54, 8 × 59 | 6 | 2,036 bytes, 201 ops | 49 | 1,065 | 2^-100.42 (2^-100.42; 2^-118.20) | 25.1% of 8,000 | 2^48.49 | 28 hours | - | - |
| 104 | `AllBlCllllf 422` | 8 | 113 | 53, 7 × 59 | 1 | 2,686 bytes, 201 ops | 44 | 1,180 | 2^-104.00 (2^-104.00; 2^-126.16) | 32.7% of 60,000 | 2^51.46 | 8.0 days | - | - |

The conditions, row by row. 1: 201 operations, 3,600 bytes, at most 100 witness items of at most 80 bytes (every spend run). 2: the Lean file builds, so TLock.ok and TLock.cover hold and claims 1 to 4 cover the lock. 3: the share kept, from count.cc. 4: about 10 spends, each accepted by the consensus library and refused with one satoshi less. 5: the CUDA and Metal solvers search the layout in mode 4 as they are (levels/README.md).

| target | 1 limits | 2 proofs | 3 signer | 4 runs: lengths, spends, mean tries, rate | extrapolated to the level's lengths: CPU here, RTX 5090, M3 GPU | 5 solver |
|---|---|---|---|---|---|---|
| 64 | holds | proved | 25.1% [computed] | 58, 8 × 59: 10 spends, all as expected: yes; mean 2^16.79 (2^16.49 expected); 0.2 M/s; longest 0 s | under a second; under a second; under a second [extrapolated; GPU rates estimated] | mode 4, as is [estimated rate] |
| 72 | holds | proved | 25.1% [computed] | 57, 8 × 59: 10 spends, all as expected: yes; mean 2^24.22 (2^24.49 expected); 46.4 M/s; longest 1 s | under a second; under a second; under a second [extrapolated; GPU rates estimated] | mode 4, as is [estimated rate] |
| 77 | holds | proved | 9.0% [computed] | 57, 8 × 59: 10 spends, all as expected: yes; mean 2^26.16 (2^25.96 expected); 48.6 M/s; longest 7 s | 1.3 s; under a second; 1.2 s [extrapolated; GPU rates estimated] | mode 4, as is [estimated rate] |
| 79 | holds | proved | 32.7% [computed] | 56, 7 × 59: 10 spends, all as expected: yes; mean 2^27.60 (2^27.46 expected); 62.1 M/s; longest 9 s | 3.0 s; under a second; 3.1 s [extrapolated; GPU rates estimated] | mode 4, as is [estimated rate] |
| 80 | holds | proved | 25.1% [computed] | 57, 8 × 59: 10 spends, all as expected: yes; mean 2^23.69 (2^24.49 expected); 49.3 M/s; longest 1 s | 2.0 min; 1.5 s; 114 s [extrapolated; GPU rates estimated] | mode 4, as is [estimated rate] |
| 85 | holds | proved | 9.0% [computed] | 57, 8 × 59: 10 spends, all as expected: yes; mean 2^25.89 (2^25.96 expected); 51.1 M/s; longest 5 s | 5.5 min; 4.3 s; 5.3 min [extrapolated; GPU rates estimated] | mode 4, as is [estimated rate] |
| 87 | holds | proved | 32.7% [computed] | 56, 7 × 59: 10 spends, all as expected: yes; mean 2^27.24 (2^27.46 expected); 64.6 M/s; longest 11 s | 12 min; 11 s; 13 min [extrapolated; GPU rates estimated] | mode 4, as is [estimated rate] |
| 88 | holds | proved | 25.1% [computed] | 57, 8 × 59: 10 spends, all as expected: yes; mean 2^25.47 (2^24.49 expected); 53.2 M/s; longest 2 s | 8.0 hours; 6.5 min; 8.1 hours [extrapolated; GPU rates estimated] | mode 4, as is [estimated rate] |
| 93 | holds | proved | 9.0% [computed] | 57, 8 × 59: 10 spends, all as expected: yes; mean 2^25.48 (2^25.96 expected); 50.9 M/s; longest 3 s | 23 hours; 18 min; 23 hours [extrapolated; GPU rates estimated] | mode 4, as is [estimated rate] |
| 95 | holds | proved | 45.3% [computed] | 56, 7 × 59: 10 spends, all as expected: yes; mean 2^26.54 (2^26.99 expected); 65.1 M/s; longest 4 s | 37 hours; 32 min; 40 hours [extrapolated; GPU rates estimated] | mode 4, as is [estimated rate] |
| 96 | holds | proved | 32.7% [computed] | 56, 7 × 59: 10 spends, all as expected: yes; mean 2^27.77 (2^27.46 expected); 64.2 M/s; longest 15 s | 52 hours; 45 min; 55 hours [extrapolated; GPU rates estimated] | mode 4, as is [estimated rate] |
| 100 | holds | proved | 25.1% [computed] | 57, 8 × 59: 10 spends, all as expected: yes; mean 2^24.91 (2^24.49 expected); 51.6 M/s; longest 1 s | 89 days; 28 hours; 86 days [extrapolated; GPU rates estimated] | mode 4, as is [estimated rate] |
| 104 | holds | proved | 32.7% [computed] | 56, 7 × 59: 10 spends, all as expected: yes; mean 2^27.59 (2^27.46 expected); 62.3 M/s; longest 8 s | 575 days; 8.0 days; 592 days [extrapolated; GPU rates estimated] | mode 4, as is [estimated rate] |
