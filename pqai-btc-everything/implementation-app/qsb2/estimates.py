"""Expected time to sign, from the expected tries of each search and rates measured before. Estimates only.

The SegWit rates are of the lock the tools make, the lock with tags over groups (docs/tags.md), at level 80's
lengths. The same rate is taken for a vault of an earlier lock, whose tries cost a little more: on the M3 the lock
with pins did 54.4 million tries a second on the GPU and 69.5 million on the CPU build, 5% and 18% under the figures
here (benchmarks/macbook-m3-hybrid.md, section 3). The legacy rates are of the optimised builds (docs/opt-cuda.md,
docs/opt-cpu.md, docs/bench-macbook-metal.md, "A faster search_metal"); the spends of docs/legacy.md, docs/p2wsh.md
and docs/bench-macbook-metal.md ran on the builds before.

RTX 5090, the CUDA build of solver/search.cu:
  P2WSH      5.40 billion tries a second: the average of five runs in a row of `p2wsh rate --solver solver/search
             --seconds 20` on the lock with tags at level 80, which gave 5.31 to 5.49 billion; an earlier run gave
             5.46 billion, and the first launch of the build 4.92 billion (benchmarks/rtx5090-segwit-tags.md). Before,
             on the lock without pins: 4.05 billion over a fixed 2^35 tries at level 80's lengths (docs/opt-cuda.md)
  legacy     modes 7 and 8 at level 124's sizes: 4.34 billion nonce tries a second, and 624, 580 and 582 million subset
             tries a second for components 1, 2 and 3 in launches of 2^21, the size the search asks at that level.
             Taken here for every level (docs/opt-cuda.md)

MacBook Pro M3, its 10-core GPU through Metal (search_metal):
  P2WSH      57.1 million tries a second, two rounds of 20 s on the lock with tags at level 80
             (benchmarks/macbook-m3-hybrid.md, section 6). Before, on the lock without pins: 51.2 million over 2^30
             tries at level 72's lengths (docs/bench-macbook-metal.md, "A faster search_metal")
  legacy     `legacy rate --solver solver/search_metal` at level 124: 53.3 million nonce tries a second, and 12.1, 12.0
             and 11.8 million subset tries a second (docs/bench-macbook-metal.md)

MacBook Pro M3, its 8 CPU cores:
  P2WSH      the ARM build with the SHA-256 instructions (search_armsha_cpu), 8 threads: 85.0 and 84.7 million tries a
             second, two rounds of 20 s on the lock with tags at level 80; 85.0 million taken here
             (benchmarks/macbook-m3-hybrid.md, section 6). Before the CPU builds were optimised: 16 to 18 million.
  legacy     the Python search on 8 processes: 2.18 million, and 1.95, 1.80 and 1.70 million. search_armsha_cpu has
             since done 52.7 million nonce tries a second and 10.3, 9.9 and 9.5 million subset tries a second
             (benchmarks/macbook-m3-hybrid.md, section 2b); those are not taken here

MacBook Pro M3, its GPU and its 8 CPU cores at once (--hybrid: search_metal with search_armsha_cpu), the M3 the
tables show:
  P2WSH      141.4 million tries a second, both rounds of 20 s on the lock with tags at level 80, each build keeping 98
             to 101% of its rate alone (benchmarks/macbook-m3-hybrid.md, section 6)
  legacy     107.3 million nonce tries a second, and 22.1, 21.6 and 20.5 million subset tries a second: the medians of
             three rounds of `legacy rate --hybrid --seconds 10` at level 124 (section 3). Five spends at level 124
             with --hybrid did not show the gain (a median of 14.1 s against 14.4 s, docs/hybrid.md)
  The builder signs with one build; --hybrid is a flag of `p2wsh spend` and `legacy spend`. So for this machine,
  before it is measured, the builder takes the rates of the build it has (SINGLE_BUILD), not these

Four cores of an Intel Xeon at 2.1 GHz with the SHA extensions and AVX-512, search_shani_cpu (docs/opt-cpu.md):
  P2WSH      42.1 million tries a second at level 64's lengths, on an earlier lock; not measured on the lock with
             tags
  legacy     33.4 million nonce tries a second, and 7.19, 6.61 and 6.59 million subset tries a second, at level 124
"""
P2WSH_GPU, P2WSH_M3 = 5.40e9, 57.1e6
P2WSH_M3_CPU = 85.0e6
P2WSH_X86_CPU = 42.1e6
P2WSH_M3_HYBRID = 141.4e6
FOUR_GPU = (4.34e9, 624e6, 580e6, 582e6)
FOUR_M3_METAL = (53.3e6, 12.1e6, 12.0e6, 11.8e6)
FOUR_M3_PYTHON = (2.18e6, 1.95e6, 1.80e6, 1.70e6)
FOUR_X86_CPU = (33.4e6, 7.19e6, 6.61e6, 6.59e6)
FOUR_M3_HYBRID = (107.3e6, 22.1e6, 21.6e6, 20.5e6)

# The machines measured above, for a choice of hardware: the P2WSH rate, and the four rates of Legacy PQSB (nonce,
# subsets 1, 2, 3). Each says which build the rates are of. The M3 is shown at its fastest: both builds at once.
HARDWARE = {
    'rtx5090': dict(name='NVIDIA RTX 5090', build='the CUDA build (search)', p2wsh=P2WSH_GPU, legacy=FOUR_GPU),
    'm3': dict(name='Apple M3', build='its GPU and 8 CPU cores at once (--hybrid)', p2wsh=P2WSH_M3_HYBRID,
               legacy=FOUR_M3_HYBRID),
    'x86-cpu': dict(name='4 x86 cores with SHA extensions', build='the CPU build (search_shani_cpu)',
                    p2wsh=P2WSH_X86_CPU, legacy=FOUR_X86_CPU),
}
# Keys of HARDWARE before the M3 was one machine, so that a choice made then still names one.
RENAMED = {'m3-gpu': 'm3', 'm3-cpu': 'm3'}

# The single builds of the M3, which the builder signs with: for this machine before it is measured, by the build it
# has. Not a choice of hardware.
SINGLE_BUILD = {
    'search_metal': dict(name='Apple M3, 10-core GPU', build='the Metal build (search_metal)', p2wsh=P2WSH_M3,
                         legacy=FOUR_M3_METAL),
    'search_armsha_cpu': dict(name='Apple M3, 8 CPU cores', build='SegWit: the ARM build (search_armsha_cpu); Legacy: Python',
                              p2wsh=P2WSH_M3_CPU, legacy=FOUR_M3_PYTHON),
}


def seconds(mode, lock, rates):
    """Expected seconds to sign this lock at these rates: mode 'segwit' takes one rate, 'legacy' four."""
    if mode == 'segwit': return lock.owner_tries() / rates
    return sum(x / r for x, r in zip(lock.figures()['tries'], rates))


def p2wsh(lock):
    """(seconds on an RTX 5090, seconds on an M3 with both builds at once, --hybrid)."""
    t = lock.owner_tries()
    return t / P2WSH_GPU, t / P2WSH_M3_HYBRID


def four(lock):
    """(seconds on an RTX 5090, seconds on an M3 with both builds at once, --hybrid) for Legacy PQSB, at the rates
    measured at level 124."""
    tries = lock.figures()['tries']
    return sum(x / r for x, r in zip(tries, FOUR_GPU)), sum(x / r for x, r in zip(tries, FOUR_M3_HYBRID))


def _two(x):
    """x to two figures, without an exponent: 0.52, 3.4, 34, 130."""
    if x >= 10: return f'{float(f"{x:.2g}"):.0f}'
    return f'{x:.2g}'


def when(s):
    """A time, rounded for a table: under 10 s to two figures, in s, ms or µs."""
    if s < 0.9995e-3: return f'{_two(s * 1e6)} µs'
    if s < 0.0995: return f'{_two(s * 1e3)} ms'
    if s < 9.95: return f'{_two(s)} s'
    if s < 120: return f'{s:.0f} s'
    if s < 7200: return f'{s / 60:.0f} min'
    if s < 3 * 86400: return f'{s / 3600:.1f} h'
    if s < 2 * 365 * 86400: return f'{s / 86400:.0f} days'
    return f'{s / 365 / 86400:.0f} years'
