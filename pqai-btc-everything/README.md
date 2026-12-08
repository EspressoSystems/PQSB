# PQAI-Bitcoin: everything from this stretch of work

2 December 2026.

| folder | what it is |
|---|---|
| `BENCHMARKS.md` | the new legacy lock's benchmarks against the paper's figures: what was measured, and the rest filled in from measured rates |
| `benchmarks/` | the RTX 5090 results, with `rtx5090-segwit-tags.md` for the solver's rate on the SegWit lock with tags; the MacBook M3 reports: `macbook-m3-hybrid.md`, the GPU and CPU builds at once and the SegWit lock with tags; `macbook-m3-metal-main.md`, the Metal builds in `implementation-app/` (legacy and SegWit, the figures in use, and the earlier spends rescaled to the faster build), and `macbook-m3-metal.md`, the earlier Metal build of `implementation-metal/` and the Python rates; and every setting of the paper at each machine's rates |
| `implementation-app/` | the current implementation, and the home of the PQSB builder: Legacy PQSB and SegWit PQSB, now the P2WSH lock with tags over groups (`docs/tags.md`; before it the lock with pins, `docs/pins.md`, with its mainnet spend), a Legacy PQSB spend at level 124 on mainnet (`docs/mainnet.md`), the solver with the GPU searches of both (CUDA, and the Metal build behind the M3 figures), optimised since (`docs/opt-*.md`), the Metal build's own record, and the builder, `tools/pqsb_app.py` (a page) and `tools/pqsb_cli.py` (the terminal) |
| `implementation-main/` | an earlier snapshot of the implementation, with the legacy lock with four components searched in Python; it records the level-80 mainnet spend |
| `implementation-cuda/` | an earlier snapshot: the same, plus the solver's modes 7 and 8 for NVIDIA GPUs and the CPU build |
| `implementation-metal/` | an earlier snapshot: the same, plus an earlier Metal build of the solver for Apple silicon |
| `earlier/segwit/` | the SegWit versions of 72 to 88 bits as scripts, their comparison with the paper, and a regtest spend at 72 bits |
| `earlier/legacy-scripts/` | the earlier legacy design (three components, 7 and 7 openings) at 205 and at 201 operations, as listings and hex |

The CUDA and Metal snapshots were written at the same time, each with its own job format for modes 7 and 8;
`implementation-app/` has both GPU searches on one job format. No file here holds a secret: lock files are never written to
this archive; the `.hex` files under `mainnet/` are public mainnet transactions, and the regtest spend is test data.
