#!/usr/bin/env python3
"""The arm64 code a compiler makes of solver/sha256_armv8.h, at -O1, -O2 and -O3: is every round written out, with the
schedule in registers, whatever the level? python3 tests/armsha_asm.py; a minute or two. Reads assembly; runs nothing
of the solver, so it needs no ARM core, and it says what the code looks like, not how fast it is.

The header's functions are fast when a compression is 16 SHA256H and 16 SHA256H2 in a row, the 12 SHA256SU0 and 12
SHA256SU1 of its schedule between them, and the schedule's four groups of words in registers. As loops that a compiler
may or may not unroll, they were that at some levels of optimisation and a loop with the schedule in memory at others.

For each level this compiles to assembly (-S) and counts, in every function with SHA-256 instructions: the four
instructions; the branches backwards (loops); the loads and stores of vector registers from and to the stack, at an
address with a computed index (`indexed`: an array in memory, indexed in a loop) and at a fixed place (`fixed`: a
caller's block or states, a constant kept there); and the stores to the stack of a register that SHA256SU1 wrote
in the same run of code (`schedule`: a group of the schedule put in memory). It does so for
  * a small file with the header's functions and callers shaped like WideOne of cpu_wide.h: the counts must be those
    of whole compressions at every level, with nothing indexed and no group of the schedule stored;
  * solver/search.cu as search_armsha_cpu is built: every function's counts must be those of whole compressions, with
    nothing indexed and no group of the schedule stored.

On an arm64 machine (Apple silicon) the compiler is $CXX, or g++ as solver/build.sh has it, with build.sh's flags.
Elsewhere it is clang++ for --target=aarch64-linux-gnu, if there is one; search.cu is then compiled against this
machine's C library headers, which is good enough to read the hashing code and for nothing else.

    python3 tests/armsha_asm.py
    python3 tests/armsha_asm.py --header old/sha256_armv8.h     # another version of the header
    python3 tests/armsha_asm.py --levels O2 O3 --keep DIR       # the assembly is left in DIR
    python3 tests/armsha_asm.py --target arm64-apple-macos13    # clang++ for another triple: the small file only"""
import argparse
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
SOLVER_SRC = os.path.join(ROOT, 'solver')
NATIVE = platform.machine().lower() in ('arm64', 'aarch64')
FAILED = 0

# The header's functions as search.cu declares them, and callers shaped like WideOne of cpu_wide.h: digest (with the
# job's skip, known only when it runs), finish, kw and kw_each.
SMALL = r'''
#include <stdint.h>
#include <stddef.h>
#define __device__
#define ROR32(x, n) (((x) >> (n)) | ((x) << (32 - (n))))
extern const uint32_t K256[64];
#include "sha256_armv8.h"

#define QSB_INL static inline __attribute__((always_inline))
#define LANES 8
static const uint32_t WIDE_IV[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
struct St { uint32_t s[LANES][8]; };
struct Job { uint32_t g_blocks, g_lock, g_skip, g_mid[8], g_pre[8], g_w[32]; };

QSB_INL void gate_words(const Job *j, uint32_t lock, uint32_t w[32]) {
    int nb = (int)j->g_blocks, at = (int)j->g_lock;
    uint32_t x = ((lock & 0xff) << 24) | ((lock & 0xff00) << 8) | ((lock >> 8) & 0xff00) | (lock >> 24);
    int wi = at >> 2, sh = 8 * (at & 3);
    for (int i = 0; i < 32; i++) {
        uint32_t v = i < 16 * nb ? j->g_w[i] : 0;
        if (i == wi) v |= x >> sh;
        if (sh && i == wi + 1) v |= x << (32 - sh);
        w[i] = v;
    }
}
QSB_INL void finish(const St &in, St &out) {
    for (int l = 0; l < LANES; l++) {
        uint32_t w[16];
        for (int i = 0; i < 8; i++) w[i] = in.s[l][i];
        w[8] = 0x80000000;
        for (int i = 9; i < 15; i++) w[i] = 0;
        w[15] = 256;
        for (int i = 0; i < 8; i++) out.s[l][i] = WIDE_IV[i];
        sha256_compress(out.s[l], w);
    }
}
__attribute__((noinline)) void caller_digest(const Job *j, const uint32_t *kw2, uint32_t lock0, St &out) {
    St mid;
    for (int l = 0; l < LANES; l++) {
        uint32_t w[32];
        gate_words(j, lock0 + (uint32_t)l, w);
        sha256_compress_from(mid.s[l], j->g_mid, j->g_pre, (int)j->g_skip, w);
        if (kw2) sha256_compress_kw(mid.s[l], kw2);
        else if (j->g_blocks == 2) sha256_compress(mid.s[l], w + 16);
    }
    finish(mid, out);
}
__attribute__((noinline)) void caller_finish(const St &in, St &out) { finish(in, out); }
__attribute__((noinline)) void caller_kw_each(St &st, const uint32_t *rows, uint32_t x0) {
    for (int l = 0; l < LANES; l++) sha256_compress_kw(st.s[l], rows + 64 * (size_t)(x0 + l));
}
__attribute__((noinline)) void caller_kw_x4(uint32_t (*s)[8], const uint32_t (*kw)[64], uint32_t n) { sha256_compress_kw_x4(s, kw, n); }
'''
# Of the small file's functions: (name, states, with a schedule). sha256_compress_kw_x4 has a loop over its blocks,
# which a compiler may unroll: any number of whole turns will do. caller_digest and caller_finish take the header's
# functions in or call them as the compiler chooses: whole compressions is all they must have.
WANT = (('sha256_compress_from', 1, 1), ('sha256_compress_kw_x4', 4, 0), ('sha256_compress_kw', 1, 0), ('sha256_compress', 1, 1))
SHA = ('sha256h', 'sha256h2', 'sha256su0', 'sha256su1')
BRANCH = re.compile(r'^(b|b\.\w+|cbz|cbnz|tbz|tbnz)$')


def test(name, good, detail=''):
    global FAILED
    FAILED += not good
    print(f"  {'ok  ' if good else 'FAIL'} {name}" + (f'   [{detail}]' if detail else ''))


def functions(path):
    """[(symbol, [(mnemonic, operands) or ('label', name)])] of an assembly file, ELF or Mach-O."""
    text = open(path).read()
    macho = '.subsections_via_symbols' in text or '__TEXT' in text
    out = []
    for line in text.splitlines():
        line = re.split(r'//|;|\s@', line)[0].rstrip()
        if not line.strip(): continue
        m = re.match(r'^([A-Za-z_.$][\w.$]*):', line)
        if m:
            label = m.group(1)
            local = label.startswith('.L') or (macho and label[0] in 'Ll')
            if not local: out.append((label, []))
            elif out: out[-1][1].append(('label', label))
            continue
        if line.lstrip().startswith('.') or not out: continue
        parts = line.split(None, 1)
        out[-1][1].append((parts[0].lower(), parts[1] if len(parts) > 1 else ''))
    return out


def count(body):
    """The SHA-256 instructions; the branches backwards; the vector loads and stores on the stack, at a computed index and
    at a fixed place; and the stores to the stack of a register that SHA256SU1 wrote since the last label (a group of
    the schedule put in memory). Read line by line, without the branches: a count for a table, not a proof."""
    c = dict.fromkeys(SHA, 0)
    seen, frame, sched = set(), {'sp', 'x29'}, set()
    back = indexed = fixed = spilled = 0
    for op, args in body:
        if op == 'label': seen.add(args); sched.clear(); continue
        name = op if BRANCH.match(op) else op.split('.')[0]          # Apple's syntax: sha256h.4s
        if name in c: c[name] += 1
        if BRANCH.match(op): back += args.split(',')[-1].strip() in seen
        dest = re.match(r'^([xw]\d+)\b', args)
        if name in ('mov', 'add', 'sub') and re.match(r'^x\d+, (sp|x29)\b', args): frame.add(dest.group(1))
        elif dest and name not in ('str', 'stp', 'stur', 'cmp', 'cmn', 'tst', 'cbz', 'cbnz', 'tbz', 'tbnz'):
            frame.discard('x' + dest.group(1)[1:])                   # the register now holds something else
        store = name in ('str', 'stp', 'stur')
        if (store or name in ('ldr', 'ldp', 'ldur')) and re.match(r'^q\d+', args):
            at = re.search(r'\[(\w+)(.*)\]', args)
            if at and at.group(1) in frame:
                if re.match(r'^,\s*[xw]\d+', at.group(2)): indexed += 1
                else: fixed += 1
                if store: spilled += sum(r in sched for r in re.findall(r'\bq(\d+)', args.split('[')[0]))
        vec = re.findall(r'\b[vqds](\d+)\b', args.split('[')[0])     # the vector registers named in front of an address
        if name == 'sha256su1': sched.add(vec[0])
        elif name == 'mov' and len(vec) == 2: (sched.add if vec[1] in sched else sched.discard)(vec[0])
        elif name == 'ldp': sched.difference_update(vec)
        elif vec and not store: sched.discard(vec[0])
    return c, back, indexed, fixed, spilled


def table(path):
    """{symbol: counts} of the functions with SHA-256 instructions, printed."""
    out = {}
    for sym, body in functions(path):
        c, back, indexed, fixed, spilled = count(body)
        if not any(c.values()): continue
        out[sym] = (c, back, indexed, fixed, spilled)
        print(f'    {c["sha256h"]:>7}{c["sha256h2"]:>9}{c["sha256su0"]:>10}{c["sha256su1"]:>10}{back:>7}{indexed:>9}{fixed:>7}{spilled:>10}  {sym[:70]}')
    return out


def whole(c):
    """Whether the counts are those of whole compressions: 16 SHA256H and 16 SHA256H2 each, and 12 SHA256SU1 for each
    one with a schedule. SHA256SU0 may be fewer: of words that are the same in two compressions, the padding of the
    second hash, a compiler computes it once."""
    return (c['sha256h'] == c['sha256h2'] and c['sha256h'] % 16 == 0 and c['sha256su1'] % 12 == 0
            and c['sha256su0'] <= c['sha256su1'] and c['sha256su1'] // 12 <= c['sha256h'] // 16)


def compiler(target):
    """(command, flags for the small file, flags for search.cu or None, a note). `target`: a triple to compile for with
    clang++, in place of this machine if it is arm64, or of aarch64-linux-gnu."""
    if NATIVE and not target:
        cxx = os.environ.get('CXX', 'g++')
        return [cxx], [], [], f'{cxx} on this arm64 machine'
    cxx = os.environ.get('CXX', 'clang++')
    if not shutil.which(cxx): return None, None, None, f'no {cxx} here'
    target = target or 'aarch64-linux-gnu'
    cross = [f'--target={target}'] + ([] if 'apple' in target else ['-march=armv8-a+sha2'])     # Apple's arm64 has sha2 on
    probe = subprocess.run([cxx] + cross + ['-x', 'c++', '-fsyntax-only', '-ffreestanding', '-nostdinc++', '-'], input='#include <arm_neon.h>\n',
                           capture_output=True, text=True)
    if probe.returncode != 0: return None, None, None, f'{cxx} here does not compile for {target}'
    return [cxx] + cross, ['-ffreestanding', '-nostdinc++'], 'overlay' if 'linux' in target else None, f'{cxx} {" ".join(cross)}'


def overlay(tmp):
    """Include directories that let search.cu compile for arm64 against this machine's C library headers: the two
    headers that ask for the machine's word size, answered, and the directories of the host's own triple, if any."""
    d = os.path.join(tmp, 'overlay')
    os.makedirs(os.path.join(d, 'gnu')); os.makedirs(os.path.join(d, 'bits'))
    open(os.path.join(d, 'gnu', 'stubs.h'), 'w').write('/* nothing: assembly only */\n')
    open(os.path.join(d, 'bits', 'wordsize.h'), 'w').write('#define __WORDSIZE 64\n#define __WORDSIZE_TIME64_COMPAT32 1\n#define __SYSCALL_WORDSIZE 64\n')
    flags = ['-isystem', d]
    try:
        triple = subprocess.run(['g++', '-dumpmachine'], capture_output=True, text=True).stdout.strip()
        version = subprocess.run(['g++', '-dumpversion'], capture_output=True, text=True).stdout.strip()
    except OSError:
        return flags
    for p in (f'/usr/include/c++/{version}', f'/usr/include/{triple}/c++/{version}', f'/usr/include/{triple}', '/usr/include'):
        if os.path.isdir(p): flags += ['-isystem', p]
    return flags


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--header', default=os.path.join(SOLVER_SRC, 'sha256_armv8.h'), help='the header to look at (solver/sha256_armv8.h)')
    ap.add_argument('--levels', nargs='+', default=['O1', 'O2', 'O3'], help='the levels of optimisation (O1 O2 O3)')
    ap.add_argument('--keep', help='a directory to leave the assembly in')
    ap.add_argument('--target', help='with clang++: the triple to compile for, e.g. arm64-apple-macos13 (the small file only)')
    a = ap.parse_args()
    cxx, small_flags, whole_flags, note = compiler(a.target)
    if cxx is None:
        print(f'  skip the arm64 code of solver/sha256_armv8.h   [{note}]\n\n0 failed, 1 skipped')
        return 0
    head = f'    {"SHA256H":>7}{"SHA256H2":>9}{"SHA256SU0":>10}{"SHA256SU1":>10}{"loops":>7}{"indexed":>9}{"fixed":>7}{"schedule":>10}  function'
    with tempfile.TemporaryDirectory(prefix='qsb-armsha-asm-') as tmp:
        out = a.keep or tmp
        os.makedirs(out, exist_ok=True)
        src = os.path.join(tmp, 'src')
        os.makedirs(src)
        for f in os.listdir(SOLVER_SRC):
            if f.endswith('.h') or f == 'search.cu': shutil.copy(os.path.join(SOLVER_SRC, f), src)
        shutil.copy(os.path.abspath(a.header), os.path.join(src, 'sha256_armv8.h'))
        open(os.path.join(src, 'small.cpp'), 'w').write(SMALL)
        if whole_flags == 'overlay': whole_flags = overlay(tmp)

        print(f'the header\'s functions and callers like cpu_wide.h\'s, compiled for arm64 with {note}')
        per_level = {}
        for level in a.levels:
            s = os.path.join(out, f'small_{level}.s')
            p = subprocess.run(cxx + small_flags + [f'-{level}', '-std=gnu++17', '-S', '-o', s, os.path.join(src, 'small.cpp')],
                               capture_output=True, text=True)
            if p.returncode != 0:
                test(f'-{level}: compiles', False, (p.stderr.strip().splitlines() or ['?'])[0][:160]); continue
            print(f'  -{level}\n{head}')
            per_level[level] = table(s)
        for name, n, sched in WANT:
            got = {}
            for level, t in per_level.items():
                # the function's own symbol; a static function taken into its only caller is counted there
                syms = [s for s in t if name in s and not any(o != name and name in o and o in s for o, *_ in WANT)]
                if not syms and name == 'sha256_compress_kw_x4': syms = [s for s in t if 'caller_kw_x4' in s]
                got[level] = t[syms[0]] if syms else None

            def written_out(g):
                if g is None: return False
                c, turns = g[0], g[0]['sha256h'] // (16 * n)
                return (turns >= 1 and (turns == 1 or n == 4) and c['sha256h'] == c['sha256h2'] == 16 * n * turns
                        and c['sha256su0'] == c['sha256su1'] == 12 * sched * turns and g[2] == 0 and g[4] == 0)
            test(f'{name}: every round written out ({16 * n} SHA256H and SHA256H2, {12 * sched} SHA256SU0 and SHA256SU1), no vector on '
                 f'the stack at a computed index, no group of the schedule stored, at {", ".join("-" + l for l in got)}',
                 bool(got) and all(written_out(g) for g in got.values()))
        for name in ('caller_digest', 'caller_finish', 'caller_kw_each'):
            got = {level: [t[s] for s in t if name in s] for level, t in per_level.items()}
            test(f'{name}: whole compressions, no vector on the stack at a computed index, no group of the schedule stored, at '
                 f'{", ".join("-" + l for l in got)}', bool(got) and all(all(whole(g[0]) and g[2] == 0 and g[4] == 0 for g in gs) for gs in got.values()))

        if whole_flags is None: return finish_()
        print('solver/search.cu as search_armsha_cpu is built' + ('' if NATIVE else ', against this machine\'s C library headers: for reading only'))
        for level in a.levels:
            s = os.path.join(out, f'search_{level}.s')
            p = subprocess.run(cxx + whole_flags + [f'-{level}', '-std=gnu++17', '-x', 'c++', '-DQSB_HOST_BUILD', '-DQSB_ARM_SHA', '-pthread',
                                                    '-S', '-o', s, os.path.join(src, 'search.cu')], capture_output=True, text=True)
            if p.returncode != 0:
                if NATIVE: test(f'search.cu at -{level}: compiles', False, (p.stderr.strip().splitlines() or ['?'])[0][:160])
                else: print(f'  skip search.cu at -{level}   [does not compile against this machine\'s headers]')
                continue
            print(f'  -{level}\n{head}')
            t = table(s)
            bad = [sym for sym, g in t.items() if not whole(g[0]) or g[2] or g[4]]
            test(f'search.cu at -{level}: {len(t)} functions with SHA-256 instructions, whole compressions in each '
                 f'({sum(g[0]["sha256h"] for g in t.values()) // 16} in all), no vector on the stack at a computed index, no group of the schedule '
                 f'stored', bool(t) and not bad,
                 ', '.join(b[:40] for b in bad[:4]))
    return finish_()


def finish_():
    print(f'\n{FAILED} failed')
    return 1 if FAILED else 0


if __name__ == '__main__':
    sys.exit(main())
