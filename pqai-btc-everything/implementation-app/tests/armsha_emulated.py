#!/usr/bin/env python3
"""The logic of solver/sha256_armv8.h, checked on a machine that is not an ARM core. python3 tests/armsha_emulated.py;
a minute or two, most of it the build of the solver and its checks against Python.

The header is written with the SHA-256 instructions of ARMv8. Here they are emulated in C (tests/neon_emul/arm_neon.h,
from the instructions' pseudocode), and search_armsha_cpu is built with that file in place of the compiler's own into a
temporary directory, on any machine with g++:

  1. the emulation itself: SHA-256 written with the emulated instructions in the usual way gives hashlib's digests;
  2. the header's four functions on the emulation: hashlib's digests again, sha256_compress_from at every skip;
  3. the emulated search_armsha_cpu against Python: the solver's checks of tests/run.py for modes 4, 7 and 8, at every
     --lanes;
  4. with --against FILE, another version of the header (say, the one before a change): the same hits from both, line
     for line, over ranges with many hits;
  5. on an arm64 machine only, where the instructions are: each emulated instruction beside the real one on random
     operands (tests/neon_emul/beside.cpp), and step 2 again on the real instructions. Elsewhere reported as skipped.

    python3 tests/armsha_emulated.py
    python3 tests/armsha_emulated.py --header old/sha256_armv8.h        # the checks on another version of the header
    python3 tests/armsha_emulated.py --against old/sha256_armv8.h       # and the hits of the two compared

What this shows: that the C around the instructions computes what search.cu's own C computes, if the emulation is what
the instructions do; step 1 pins that down for the two ways the header uses them (four rounds; four schedule words),
and step 5 for each instruction, once it has run on an ARM core. What it does not show: anything about speed, or about
the code a compiler makes for arm64 (tests/armsha_asm.py looks at that), or that the build of an ARM machine is right:
that is tests/run.py on such a machine, which checks solver/search_armsha_cpu there as solver/build.sh built it.

Steps 1 to 4 run the emulation on an ARM machine too: they put tests/neon_emul first on the include path."""
import argparse
import hashlib
import importlib.util
import os
import platform
import random
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
from qsb2 import legacy, legacy_four, legacy_four_solver as f4, p2wsh_pins, solver  # noqa: E402
from qsb2.tx import Tx, Input, SEQ_NO_RELATIVE  # noqa: E402

EMUL = os.path.join(HERE, 'neon_emul')
SOLVER_SRC = os.path.join(ROOT, 'solver')
CXX = os.environ.get('CXX', 'g++')
ARM = platform.machine().lower() in ('arm64', 'aarch64')
# the emulation in place of the compiler's arm_neon.h; on an ARM machine it must be told that this is meant
USE_EMUL = ['-I', EMUL] + (['-DQSB_NEON_EMUL_ON_ARM'] if ARM else [])
FAILED = SKIPPED = 0


def test(name, good, detail=''):
    global FAILED
    FAILED += not good
    print(f"  {'ok  ' if good else 'FAIL'} {name}" + (f'   [{detail}]' if detail else ''))


def skip(name, why):
    global SKIPPED
    SKIPPED += 1
    print(f'  skip {name}   [{why}]')


def shown(path):
    """A path below the repository as it is written there; any other in full."""
    return os.path.relpath(path, ROOT) if os.path.abspath(path).startswith(ROOT + os.sep) else path


def compile_(args, what):
    p = subprocess.run([CXX, '-O2', '-std=gnu++17'] + args, capture_output=True, text=True)
    if p.returncode != 0: test(f'{what}: compiles', False, (p.stderr.strip().splitlines() or ['?'])[0][:160])
    return p.returncode == 0


def messages():
    """The messages of FIPS 180-4's examples, lengths around the padding's edges, and random ones."""
    out = [b'', b'abc', b'abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq',
           b'abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu',
           b'a' * 1_000_000]
    rnd = random.Random(256)
    out += [rnd.randbytes(n) for n in (1, 3, 4, 55, 56, 57, 63, 64, 65, 119, 120, 121, 127, 128, 129, 183, 184, 256, 1000)]
    out += [rnd.randbytes(rnd.randrange(0, 400)) for _ in range(300)]
    return out


def digests(binary, msgs):
    """{route: [digest of each message]} as tests/neon_emul/check.cpp prints them."""
    p = subprocess.run([binary], input=''.join(m.hex() + '\n' for m in msgs), capture_output=True, text=True)
    out = {}
    if p.returncode != 0: return out
    for line in p.stdout.splitlines():
        route, digest = line.split()
        out.setdefault(route, []).append(digest)
    return out


def vectors(tmp, header):
    msgs = messages()
    want = [hashlib.sha256(m).hexdigest() for m in msgs]
    src = os.path.join(EMUL, 'check.cpp')

    print('the emulated instructions (tests/neon_emul/arm_neon.h) against hashlib')
    exe = os.path.join(tmp, 'check_emul')
    if not compile_(USE_EMUL + ['-o', exe, src], 'tests/neon_emul/check.cpp'): return False
    got = digests(exe, msgs)
    test(f'SHA-256 as FIPS 180-4 writes it, in C: {len(msgs)} messages as hashlib', got.get('plain') == want)
    good = got.get('emul') == want
    test(f'SHA-256 with the emulated SHA256H, SHA256H2, SHA256SU0 and SHA256SU1: {len(msgs)} messages as hashlib', good)
    if not good: return False

    return header_vectors(tmp, header, msgs, want, True)


def header_vectors(tmp, header, msgs, want, emulated):
    """The header's four functions against hashlib, on the emulated instructions or on this machine's own."""
    src = os.path.join(EMUL, 'check.cpp')
    print(f'{shown(header)} on the {"emulated" if emulated else "real"} instructions, against hashlib')
    exe = os.path.join(tmp, 'check_header' if emulated else 'check_real')
    if not compile_((USE_EMUL if emulated else []) + [f'-DQSB_CHECK_HEADER="{header}"', '-o', exe, src], 'check.cpp with the header'):
        return False
    got = digests(exe, msgs)
    test(f'sha256_compress: {len(msgs)} messages as hashlib', got.get('compress') == want)
    bad = [k for k in range(16) if got.get(f'from{k}') != want]
    test(f'sha256_compress_from at skip 0 to 15: {len(msgs)} messages as hashlib at each', not bad, f'wrong at skip {bad}' if bad else '')
    test(f'sha256_compress_kw: {len(msgs)} messages as hashlib', got.get('kw') == want)
    bad = [k for k in range(4) if got.get(f'x4.{k}') != [hashlib.sha256(bytes([k + 1]) * 64 + m).hexdigest() for m in msgs]]
    test(f'sha256_compress_kw_x4, four states over the same blocks: {len(msgs)} messages as hashlib for each state', not bad,
         f'wrong for state {bad}' if bad else '')
    return FAILED == 0


def build(tmp, name, header):
    """search_armsha_cpu with `header` as sha256_armv8.h and the emulated instructions, in tmp/name. The path, or None."""
    src, out = os.path.join(tmp, name + '_src'), os.path.join(tmp, name)
    os.makedirs(src); os.makedirs(out)
    for f in os.listdir(SOLVER_SRC):
        if f.endswith('.h') or f == 'search.cu': shutil.copy(os.path.join(SOLVER_SRC, f), src)
    shutil.copy(header, os.path.join(src, 'sha256_armv8.h'))
    exe = os.path.join(out, 'search_armsha_cpu')
    good = compile_(['-x', 'c++', '-DQSB_HOST_BUILD', '-DQSB_ARM_SHA'] + USE_EMUL + ['-pthread', '-o', exe, os.path.join(src, 'search.cu')],
                    f'search_armsha_cpu with {shown(header)}')
    return exe if good else None


def against_python(directory):
    """The solver's checks of tests/run.py for modes 4, 7 and 8 on the builds in `directory`: here the emulated one alone."""
    global FAILED
    spec = importlib.util.spec_from_file_location('qsb_tests_run', os.path.join(HERE, 'run.py'))
    run = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(run)
    saved, solver.SOLVER_DIR = solver.SOLVER_DIR, directory
    try:
        run.p2wsh_solver_hits()
        run.legacy_four_solver_hits()
    finally:
        solver.SOLVER_DIR = saved
    FAILED += len(run.failed)
    if run.skipped: test('none of the solver\'s checks skipped', False, '; '.join(run.skipped))


def same_hits(a, b, name_b):
    """The two builds' hits over ranges with many hits: mode 4 at the level-64 lock, modes 7 and 8 at D = 59. At --lanes
    0 (the kernels, which call the header for every hash), 1 (cpu_wide.h's walk through the header, one try at a time)
    and 4 (vectors, the header for the tries they let through)."""
    print(f'the hits of the emulated build with this header and with {name_b}')
    lock = p2wsh_pins.PinLock.level(64)
    tx = Tx(2, 0); tx.inputs.append(Input('ab' * 32, 0)); tx.outputs.append((45_000, b'\x00\x14' + bytes(20)))
    tx.inputs[0].sequence = SEQ_NO_RELATIVE | 1
    count = 1 << 22
    job = solver.job(lock, tx, 50_000, count=count)
    lock4 = legacy_four.Lock.level(124, (59,) * 4)
    pre = legacy._Pre(('d4' * 32, 1), [(66_000, b'\x00\x14' + bytes(range(20)))])
    lt, seq0, nseq, nrank = 600_000_321, 70_000, 1 << 16, 1 << 14
    tl = pre.tail(seq0 + 3, lt)
    taken, comps = set(), []
    for i in (1, 2, 3):
        comps.append(f4.Component(lock4, i, pre, tl, taken)); taken |= set(comps[-1].entry[-lock4.t[i - 1]:])
    for lanes in (0, 1, 4):
        ex = ['--lanes', lanes]
        got = [sorted(' '.join(l) for l in solver._run(x, [job], ['--max-hits', 1 << 30] + ex, cpu_batch=1 << 14) if l and l[0] == 'HIT')
               for x in (a, b)]
        test(f'mode 4, --lanes {lanes}: the same {len(got[0]):,} hits over {count:,} locktimes', got[0] == got[1] and len(got[0]) > 0,
             f'{len(got[1]):,} from the other')
        got = [sorted(f4.run_nonce(lock4, pre, lt, seq0, nseq, x, 1 << 30, ex, cpu_batch=f4.SMALL_BATCH)[0]) for x in (a, b)]
        test(f'mode 7, --lanes {lanes}: the same {len(got[0]):,} hits over {nseq:,} sequence numbers', got[0] == got[1] and len(got[0]) > 0,
             f'{len(got[1]):,} from the other')
        for comp in comps:
            r0 = comp.subsets // 3
            got = [sorted(f4.run_subset(comp, r0, nrank, x, 1 << 30, ex, cpu_batch=f4.SMALL_BATCH)[0]) for x in (a, b)]
            test(f'mode 8, component {comp.i}, --lanes {lanes}: the same {len(got[0]):,} hits over {nrank:,} ranks',
                 got[0] == got[1] and len(got[0]) > 0, f'{len(got[1]):,} from the other')


def beside(tmp, header):
    """On an arm64 machine: each emulated instruction beside the real one, and the header on the real instructions."""
    print('the emulated instructions beside the real ones')
    if not ARM:
        skip('each emulated instruction against the real one on random operands; the header on the real instructions',
             'this machine is not arm64: run this test on Apple silicon')
        return
    exe = os.path.join(tmp, 'beside')
    if compile_(['-o', exe, os.path.join(EMUL, 'beside.cpp')], 'tests/neon_emul/beside.cpp'):
        p = subprocess.run([exe], capture_output=True, text=True)
        words = p.stdout.split()
        got = dict(zip(words[::2], words[1::2]))
        test(f'SHA256H, SHA256H2, SHA256SU0, SHA256SU1 and the addition: the emulation as this machine\'s instructions on '
             f'{int(got.get("sets", 0)):,} random operand sets', p.returncode == 0 and len(got) == 6 and int(got['sets']) > 0, p.stdout.strip())
    msgs = messages()
    header_vectors(tmp, header, msgs, [hashlib.sha256(m).hexdigest() for m in msgs], False)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--header', default=os.path.join(SOLVER_SRC, 'sha256_armv8.h'), help='the header to check (solver/sha256_armv8.h)')
    ap.add_argument('--against', help='another version of the header: the two builds must report the same hits')
    a = ap.parse_args()
    header = os.path.abspath(a.header)
    with tempfile.TemporaryDirectory(prefix='qsb-armsha-') as tmp:
        if vectors(tmp, header):
            print('search_armsha_cpu, built with the emulated instructions')
            exe = build(tmp, 'emulated', header)
            if exe:
                test(f'built: {CXX} -O2 -std=gnu++17 -x c++ -DQSB_HOST_BUILD -DQSB_ARM_SHA -I tests/neon_emul -pthread search.cu', True)
                against_python(os.path.dirname(exe))
                if a.against:
                    other = build(tmp, 'against', os.path.abspath(a.against))
                    if other: same_hits(exe, other, a.against)
        else:
            test('the emulated build and its checks: not run, since the checks above failed', False)
        beside(tmp, header)
    print(f'\n{FAILED} failed' + (f', {SKIPPED} skipped' if SKIPPED else ''))
    return 1 if FAILED else 0


if __name__ == '__main__':
    sys.exit(main())
