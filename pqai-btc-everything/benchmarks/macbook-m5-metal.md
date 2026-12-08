# The searches on a MacBook's M5 GPU, and a CPU build finding

The searches of both locks (`qsb2/p2wsh_pins.py`, `qsb2/legacy_four.py`) on the GPU of an Apple M5, through the
Metal build of the solver, `search_metal`. Marks: **[measured]** ran on this machine; **[estimate]** is computed
from measured rates. Nothing was broadcast: no node was run, no key was drawn, no coin was touched.

## The machine

| | |
|---|---|
| model | `Mac17,4` |
| chip | Apple M5 (`machdep.cpu.brand_string`): 10 CPU cores, a 10-core GPU, Metal 4 |
| memory | 24 GB |
| system | macOS 26.6.2 |
| compiler | Apple clang 21.0.0, Command Line Tools; no Xcode |
| power | on mains |
| other load | none beyond the window server |

## The build

`solver/build.sh` builds `search_metal` with no Xcode present: the kernels are built into the program as source
and compiled by Metal when it starts, as on the M3 in `macbook-m3-metal.md`. `search_cpu` and `search_armsha_cpu`
build; `nvcc` is absent, so the CUDA build is skipped and `search_metal` is the solver the tools pick.

## The rates [measured]

Three rounds each with `--seconds 6`, default settings, on the lock of the level named.

| | | M5 | M3, `macbook-m3-metal-main.md` | ratio |
|---|---|---|---|---|
| SegWit PQSB, the lock with pins | level 80 | **71.4 M tries a second** (71.06, 71.51, 71.51) | 51.6 M | 1.38x |
| Legacy PQSB, the nonce component | level 124 | **72.0 M a second** (71.87, 71.97, 72.16) | 53.3 M | 1.35x |
| Legacy PQSB, subset components | level 124 | **15.8, 15.7, 15.0 M a second** | ~12 M | ~1.3x |

```sh
python3 -m qsb2 p2wsh rate --seconds 6
python3 -m qsb2 legacy rate --solver solver/search_metal --seconds 6
```

## Expected times [estimate: the expected tries at this rate]

| SegWit PQSB | tries | time |
|---|---|---|
| level 64 | 2^15.79 | under a second |
| level 72 | 2^23.79 | under a second |
| level 80 | 2^31.79 | 52 s |
| level 87 | 2^37.79 | 55 min |
| level 88 | 2^39.79 | 3.7 h |
| level 95 | 2^45.79 | 10 days |

| Legacy PQSB | tries | time |
|---|---|---|
| level 92 | 2^19.80 | under a second |
| level 100 | 2^26.11 | 1 s |
| level 108 | 2^27.25 | 5 s |
| level 116 | 2^28.05 | 11 s |
| level 124 | 2^28.71 | **19 s** |
| level 132 | 2^35.15 | 10 min |
| level 140 | 2^41.27 | 13.4 h |

The M3 gave 24 s at Legacy level 124 and 72 s at SegWit level 80; the M5 gives 19 s and 52 s.

## What a laptop does with the layout of the paper, not built here [estimate]

The multi-position pin layout of the paper (105 commitments, 3 pins, the 2,526-byte witness script) needs about
2^28.73 tries at an 80-bit forgery target, eight times fewer than the 79-commitment layout this build uses
(2^31.79). At the measured candidate rate, and with the paper's argument that the pin filter runs only on the
~4 candidates that pass the eight distance checks, so the candidate rate transfers:

| | tries | time at 71.4 M a second |
|---|---|---|
| 80 bits, multi-position pins | 2^28.73 | **6.3 s** |
| 88 bits, multi-position pins | 2^36.73 | 27 min |

The layout is formalized in `pqsb-lean/MultiPins.lean`, not implemented in `qsb2`. The projection assumes it can be
built within the same 201-operation budget the Lean development checks; that is the open question, not the rate.

## A CPU build finding: -O3 is 5.5x slower on arm64 [measured]

`solver/build.sh` compiles the CPU builds with `-O2`. PR #4 reports 1.26x from `-O3`. On this machine the opposite
holds, and reproducibly so: four rounds each, `p2wsh rate` on the level-80 lock, `search_armsha_cpu` built from the
same source with the two flags and nothing else changed.

| build | tries a second |
|---|---|
| `-O2` (the shipped flag) | 47.93, 46.77, 42.71, 40.73 M |
| `-O3` | 8.14, 8.32, 8.21 M |
| `-O3 -fno-slp-vectorize` | 8.21 M |
| `-O3 -fno-unroll-loops` | 8.03 M |

So the win of PR #4 does not transfer to arm64, and applying it unconditionally would make every Apple silicon and
ARM Linux CPU build about five times slower. Gating it on the architecture keeps the x86-64 result and leaves arm64
alone:

```sh
case "$(uname -m)" in
    x86_64|amd64) OPT=-O3 ;;
    *)            OPT=-O2 ;;
esac
g++ $OPT -std=gnu++17 -x c++ -DQSB_HOST_BUILD -pthread -o search_cpu search.cu
```

The cause of the arm64 regression is not identified here, and these further rounds narrow it:

| build | tries a second |
|---|---|
| plain C build, no `QSB_ARM_SHA`, `-O2` | 3.15 M |
| the same, `-O3` | 3.14 M |
| `search_armsha_cpu`, `qsb_sha_rounds` marked `noinline`, `-O2` | 5.21 M |
| the same, `-O3` | 6.28 M |

So `-O3` costs nothing on the generic path, and the loss is in the SHA-256 instructions path only (`sha256_armv8.h`).
Not inlining `qsb_sha_rounds` makes both builds worse, which points at the inlined form with `q0` folded rather than
at the call.

## Beside the CPU build [measured]

`search_armsha_cpu` at `-O2`, as the tools run it, reaches 40.7 to 47.9 million tries a second on SegWit PQSB and
holds about 8.6 of the 10 cores. The GPU is therefore 1.6 times the CPU here: on Apple silicon the SHA-256
instructions carry most of the work, and Metal adds comparatively little. Level 80 is 52 s on the GPU and about 83 s
on the CPU.

## What was not measured

* No regtest node and no spend. The rates are the solver's alone, and every end-to-end figure above is an
  estimate from them.
* No sweep of ranks a thread or tries a launch, which the M3 report did; the defaults were used.
* No `search.metallib` path: there is no Xcode here, so the kernels are compiled at start.
