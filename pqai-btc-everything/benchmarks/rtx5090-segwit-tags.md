# SegWit PQSB on one RTX 5090: the solver's rate on the lock with tags

7 December 2026. The first GPU measurement of the lock with tags over groups (`implementation-app/docs/tags.md`, whose
GPU times are **[estimated]** from a rate measured on an earlier lock). Rates only: no spend was made, no lock file
was written, and nothing went to a node or to mainnet. No solver or `qsb2` code was changed for this. Marks:
**[measured]** ran on this machine; **[estimate]** is the expected tries at a measured rate. Every run made is
reported.

## The machine

| | |
|---|---|
| GPU | NVIDIA GeForce RTX 5090, 32 GB, driver 610.88, power limit 575 W |
| CPU | AMD Ryzen 7 9800X3D, 8 cores |
| memory | 32 GB |
| system | Windows 11 Pro (build 26300); every run in WSL 2: Ubuntu 24.04.5 LTS, kernel 6.6.87.2-microsoft-standard-WSL2 |
| CUDA | nvcc 12.9.86 (conda-forge `cuda-nvcc` 12.9.86 and `cuda-cudart-dev` 12.9.79, in a user-local environment; no system CUDA toolkit) |
| host compiler | g++ 13.3.0 (Ubuntu 13.3.0-6ubuntu2~24.04.1) |
| Python | 3.12.3 |
| other load | before each set of runs the GPU was at 0 to 2% and its idle clock; desktop apps were open (browsers, Slack, Discord, Steam), none computing on the GPU |

## The build

The code is `main` at `c077158`. `solver/build.sh` as it is: `nvcc -O3 -o search search.cu`, no `-arch`, so the
binary carries PTX that the driver compiles for sm_120 at its first launch and keeps in its cache
(`implementation-app/docs/opt-cuda.md`). nvcc printed only its warning that offline compilation for architectures before
sm_75 is deprecated. The checkout was a Windows one with CRLF line endings, which `sh` refuses, so `build.sh` was fed
to `sh` with the carriage returns stripped; no file was changed.

## How the rate is measured

`python3 -m qsb2 p2wsh rate --solver solver/search --seconds 20`, in `implementation-app/`. `solver.rate` runs the
signer's search on `TagLock.level(80)`, the lock at level 80's lengths, made in memory: jobs over the locktimes of a
few sequence numbers at one transaction. A short first run sizes the timed run; the rate counts only the timed run's
tries and the solver's own seconds (its search, not the start of the process). At this rate the timed run reaches the
cap of 200 jobs of 2^29 locktimes: 107,374,182,400 tries, about 20 s.

## Rates [measured]

Runs 1 and 2 ran one after the other, run 1 the first launch of the new binary. Runs 3 to 7 are a later set of five,
one after the other.

| run | tries a second | tries | in the solver | level 80, expected | level 88, expected |
|---|---|---|---|---|---|
| 1 | 4,917,488,978 | 97,710,505,984 | 19.87 s | under a second | 10 s |
| 2 | 5,458,778,973 | 107,374,182,400 | 19.67 s | under a second | 9 s |
| 3 | 5,352,651,167 | 107,374,182,400 | 20.06 s | under a second | 9 s |
| 4 | 5,403,834,041 | 107,374,182,400 | 19.87 s | under a second | 9 s |
| 5 | 5,486,672,580 | 107,374,182,400 | 19.57 s | under a second | 9 s |
| 6 | 5,436,667,463 | 107,374,182,400 | 19.75 s | under a second | 9 s |
| 7 | 5,310,295,865 | 107,374,182,400 | 20.22 s | under a second | 9 s |

Runs 3 to 7: 5.40 billion tries a second on average, median 5.40 billion, from 5.31 to 5.49 billion (3.3% of the
average; standard deviation 1.3%). Run 2, 5.46 billion, falls inside that range. Run 1 was 4.92 billion, 9% under
the average. Its sizing run was slow too, so its timed run covered 182 jobs, not 200. The first launch is the likely
cause (the driver compiling the PTX, or the GPU leaving its idle clocks), but that was not established.

## Expected time to sign [estimate]

As run 2 printed it, at 5.46 billion tries a second; levels 80 and 88 for every run are in the table above.

| level | signer's tries | expected time |
|---|---|---|
| 64 | 2^11.46 | under a second |
| 72 | 2^19.46 | under a second |
| 77 | 2^24.90 | under a second |
| 79 | 2^26.99 | under a second |
| 80 | 2^27.46 | under a second |
| 85 | 2^32.90 | 1 s |
| 87 | 2^34.99 | 6 s |
| 88 | 2^35.46 | 9 s |
| 93 | 2^40.90 | 6 min |
| 95 | 2^42.99 | 27 min |

5.40 billion is 1.33 times the 4.05 billion that `qsb2/estimates.py` takes for an RTX 5090, so the RTX 5090 column of
`docs/tags.md`'s "Times" table is about a third longer than these runs give (12 s at level 88, against 9 s here). The
two figures are not like for like: the 4.05 billion was measured over a fixed 2^35 tries on an earlier SegWit lock,
on another day.

Since this was written `qsb2/estimates.py` takes 5.40 billion, the average of runs 3 to 7, and the tables of
`docs/tags.md` and the READMEs are at that rate.

## Caveats

* The runs were in WSL 2, not native Linux or Windows.
* Rates only, at level 80's lengths. Every other level's time is its expected tries at that rate; its own lengths
  were not measured.
* No spend was made: the "What has not run" of `docs/tags.md` still holds for spends on a node and at the real
  lengths of levels 85 to 95.
