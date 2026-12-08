#!/usr/bin/env python3
"""Adversarial differential fuzzing & mutation-testing suite for PQSB Lean 4 Bitcoin Script.

Attacks `PQSB/Script/Core.lean`, `PQSB/Script/SegwitBytecode.lean`,
`PQSB/Script/LegacyBytecode.lean`, and `ScriptConformance/` (`pqsb-script-check`)
against Bitcoin Core's `bitcoinconsensus` (`qsb_verify`, `VERIFY_ALL_PRE_TAPROOT`), covering:
  1. Pubkey encoding attacks (compressed, uncompressed, 0x06/0x07 hybrid valid & wrong parity,
     off-curve, x>=p / y>=p, infinity, 20B/32B hashes, 0x30 fake DER pubkeys, empty) across
     OP_CHECKSIG, OP_CHECKSIG OP_NOT, OP_CHECKSIGVERIFY, OP_CHECKMULTISIG[VERIFY] in SegWit & Legacy.
  2. DER & ECDSA boundary attacks (r=0, r=q, r=q+1, 34B r=2^264, 73B/74B boundary, s=0, s=q,
     high-S, non-minimal padding, negative high-bit, truncated/wrong-len/trailing DER, empty sig,
     NULLFAIL-off vs DERSIG-on abort-vs-false).
  3. Full 256-byte SignatureHash attacks (all 256 bytes 0x00..0xff in BIP 143 & Legacy, multi-in/out,
     Legacy SIGHASH_SINGLE uint256::ONE bug for 0x03/0x23/0x83/0xe3, multiple OP_CODESEPARATORs).
  4. Legacy FindAndDelete & OP_CHECKMULTISIG[VERIFY] attacks (1B empty-sig deleting OP_0 via
     consensus-observable non-strict-DER oracle, 9B dummy sig, full DER sig, inside-push non-deletion,
     NULLDUMMY, nk=0/20/21, ns>nk, nOpCount 201 vs 202 with +nk).
  5. CScriptNum & stack/push/script limit attacks (non-minimal <=4B, 5B arithmetic overflow into
     castToBool vs decodeNum, 5B negative zero 0x0000000080, negative/OOB OP_PICK/OP_ROLL,
     main+alt stack 1000 vs 1001, push 520 vs 521, script 10000 vs 10001).
  6. Control-flow & disabled-opcode attacks (all 15 disabled opcodes + OP_VERIF/VERNOTIF in
     unexecuted OP_IF branches, OP_RESERVED/VER/RETURN executed vs unexecuted, unbalanced IF/ELSE/ENDIF,
     unexecuted nOpCount).
  7. SegWit PQSB mainnet/pins-88-1 witness tampering (duplicate/negative/OOB/non-minimal 2B..5B indices,
     pinned & unpinned swaps, CLEANSTACK violations, bit flips in T_i/H_i/tag_i/sig_ord, 20B hash &
     0x30 DER pubkey substitutions, 65B 0x06/0x07 hybrid key conversions).
  8. Bare-Legacy non-push-only scriptSig & BIP 141/144/P2SH wrapper regressions (OP_1 OP_DUP, OP_ADD,
     OP_CODESEPARATOR reset, altstack reset, 150+150 nOpCount reset, WITNESS_UNEXPECTED, P2WPKH,
     wrong-length v0, malleated v1..16, all-zero/neg-zero witness program CastToBool, P2SH-P2WSH
     WITNESS_MALLEATED_P2SH, P2SH OP_PUSHDATA4, BIP 144 superfluous witness marker, malformed tx bytes).
  9. Deterministic seeded randomized differential fuzzer (250+ generated VM & signature/multisig cases;
     excludes only unmodeled 0xb1/0xb2 CLTV/CSV unused by PQSB locks).
 10. Mutation-testing harness strictly inside `tempfile.TemporaryDirectory()` (zero workspace pollution):
     copies `pqsb-lean/PQSB/Script/SegwitBytecode.lean` and `pqsb-lean/PQSB/Script/LegacyBytecode.lean`,
     applies 12 SegWit + 12 Legacy targeted single-point source mutations, compiles and evaluates
     the verbatim mutated Lean definitions via `lake env lean --run`, and verifies 100% kills on both
     emitter byte-equality conformance and live spend verification.
 11. Legacy PQSB mainnet/legacy-124-1 adversarial tampering & FindAndDelete collision attacks
     (OP_DEPTH 57 guard, non-push-only 57-item scriptSig, clamped scalar OP_MIN boundaries,
     unclamped auxiliary OP_ROLL targets including FLOOR=0x42 / scalar commitments / retained S,B /
     witness smuggling / intra- & cross-slot reuse, hybrid pubkeys, and 9-byte J_e collisions).
"""
import argparse
import hashlib
import os
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile

APP_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO_ROOT = os.path.dirname(os.path.dirname(APP_DIR))
sys.path.insert(0, APP_DIR)

from qsb2 import ecc, legacy, legacy_four, p2wsh_pins  # noqa: E402
from qsb2.script import (  # noqa: E402
    MAX_PUSH,
    MAX_SCRIPT,
    OP_0,
    OP_1,
    OP_2DROP,
    OP_2DUP,
    OP_2SWAP,
    OP_3DUP,
    OP_ADD,
    OP_CHECKMULTISIG,
    OP_CHECKMULTISIGVERIFY,
    OP_CHECKSIG,
    OP_CHECKSIGVERIFY,
    OP_CODESEPARATOR,
    OP_DEPTH,
    OP_DROP,
    OP_DUP,
    OP_EQUALVERIFY,
    OP_HASH160,
    OP_MIN,
    OP_OVER,
    OP_PICK,
    OP_RIPEMD160,
    OP_ROLL,
    OP_ROT,
    OP_SHA1,
    OP_SHA256,
    OP_SIZE,
    OP_SWAP,
    OP_TUCK,
    decode_num,
    encode_num,
    find_and_delete,
    hash160,
    num,
    parse as parse_script,
    push,
    push_value,
    sha256d,
    strip_separators,
)
from qsb2.tx import Input, Tx, parse_tx, varint  # noqa: E402

# Additional opcodes not exported by qsb2.script
OP_PUSHDATA1 = 0x4C
OP_PUSHDATA2 = 0x4D
OP_PUSHDATA4 = 0x4E
OP_1NEGATE = 0x4F
OP_RESERVED = 0x50
OP_2 = 0x52
OP_3 = 0x53
OP_4 = 0x54
OP_NOP = 0x61
OP_VER = 0x62
OP_IF = 0x63
OP_NOTIF = 0x64
OP_VERIF = 0x65
OP_VERNOTIF = 0x66
OP_ELSE = 0x67
OP_ENDIF = 0x68
OP_VERIFY = 0x69
OP_RETURN = 0x6A
OP_TOALTSTACK = 0x6B
OP_FROMALTSTACK = 0x6C
OP_2OVER = 0x70
OP_2ROT = 0x71
OP_IFDUP = 0x73
OP_NIP = 0x77
OP_CAT = 0x7E
OP_SUBSTR = 0x7F
OP_LEFT = 0x80
OP_RIGHT = 0x81
OP_INVERT = 0x83
OP_AND = 0x84
OP_OR = 0x85
OP_XOR = 0x86
OP_EQUAL = 0x87
OP_RESERVED1 = 0x89
OP_RESERVED2 = 0x8A
OP_1ADD = 0x8B
OP_1SUB = 0x8C
OP_2MUL = 0x8D
OP_2DIV = 0x8E
OP_NEGATE = 0x8F
OP_ABS = 0x90
OP_NOT = 0x91
OP_0NOTEQUAL = 0x92
OP_SUB = 0x94
OP_MUL = 0x95
OP_DIV = 0x96
OP_MOD = 0x97
OP_LSHIFT = 0x98
OP_RSHIFT = 0x99
OP_BOOLAND = 0x9A
OP_BOOLOR = 0x9B
OP_NUMEQUAL = 0x9C
OP_NUMEQUALVERIFY = 0x9D
OP_NUMNOTEQUAL = 0x9E
OP_LESSTHAN = 0x9F
OP_GREATERTHAN = 0xA0
OP_LESSTHANOREQUAL = 0xA1
OP_GREATERTHANOREQUAL = 0xA2
OP_MAX = 0xA4
OP_WITHIN = 0xA5
OP_HASH256 = 0xAA
OP_NOP1 = 0xB0
OP_NOP4 = 0xB3
OP_NOP10 = 0xB9

DISABLED_OPCODES = [
    ("OP_CAT", OP_CAT),
    ("OP_SUBSTR", OP_SUBSTR),
    ("OP_LEFT", OP_LEFT),
    ("OP_RIGHT", OP_RIGHT),
    ("OP_INVERT", OP_INVERT),
    ("OP_AND", OP_AND),
    ("OP_OR", OP_OR),
    ("OP_XOR", OP_XOR),
    ("OP_2MUL", OP_2MUL),
    ("OP_2DIV", OP_2DIV),
    ("OP_MUL", OP_MUL),
    ("OP_DIV", OP_DIV),
    ("OP_MOD", OP_MOD),
    ("OP_LSHIFT", OP_LSHIFT),
    ("OP_RSHIFT", OP_RSHIFT),
]

DEFAULT_QSB_VERIFY = os.path.join(APP_DIR, "verifier", "target", "release", "qsb_verify")
DEFAULT_LEAN_BIN = os.path.join(REPO_ROOT, "pqsb-lean", ".lake", "build", "bin", "pqsb-script-check")
SEGWIT_BYTECODE_LEAN = os.path.join(REPO_ROOT, "pqsb-lean", "PQSB", "Script", "SegwitBytecode.lean")
LEGACY_BYTECODE_LEAN = os.path.join(REPO_ROOT, "pqsb-lean", "PQSB", "Script", "LegacyBytecode.lean")
MAINNET_DIR = os.path.join(APP_DIR, "mainnet")

_HEX_RE = re.compile(r"\A[0-9a-fA-F]+\Z")
_EMITTED_HEX_RE = re.compile(rb"\A(?:[0-9a-f]{2})+\Z")
_MUTANT_RECORD_RE = re.compile(rb"\A([A-Za-z0-9_]+) ((?:[0-9a-f]{2})+)\Z")


def require(condition, message):
    """An archive or control check that also holds under `python3 -O`, which strips `assert`."""
    if not condition:
        raise RuntimeError(f"control check failed: {message}")


def decode_emitted_script(stdout, what):
    """Decode emitter stdout: exactly one newline-terminated line of lowercase hex byte pairs."""
    if not stdout.endswith(b"\n") or not _EMITTED_HEX_RE.match(stdout[:-1]):
        raise RuntimeError(f"malformed {what} output: {stdout[:60]!r}")
    return bytes.fromhex(stdout[:-1].decode("ascii"))


def parse_mutant_records(stdout, labels):
    """Decode mutant-runner stdout: exactly one `<label> <lowercase hex>` line per requested label."""
    records = stdout.split(b"\n")
    if records.pop() != b"":
        raise RuntimeError("mutant runner output does not end with a newline")
    out_map = {}
    for record in records:
        match = _MUTANT_RECORD_RE.match(record)
        if match is None:
            raise RuntimeError(f"malformed mutant runner record: {record[:60]!r}")
        label = match.group(1).decode("ascii")
        if label not in labels:
            raise RuntimeError(f"unexpected mutant runner label: {label!r}")
        if label in out_map:
            raise RuntimeError(f"duplicate mutant runner label: {label!r}")
        out_map[label] = bytes.fromhex(match.group(2).decode("ascii"))
    missing = sorted(set(labels) - set(out_map))
    if missing:
        raise RuntimeError(f"mutant runner output is missing labels: {missing}")
    return out_map


# ---------------------------------------------------------------------------
# Fail-closed binary resolution & subprocess execution
# ---------------------------------------------------------------------------


def resolve_qsb_verify(explicit=None):
    path = os.path.abspath(explicit if explicit is not None else DEFAULT_QSB_VERIFY)
    if os.path.isfile(path) and os.access(path, os.X_OK):
        return path
    raise RuntimeError(f"qsb_verify not found/executable at {path} (pass --qsb-verify if built elsewhere)")


def resolve_lean_bin(explicit=None):
    path = os.path.abspath(explicit if explicit is not None else DEFAULT_LEAN_BIN)
    if not (os.path.isfile(path) and os.access(path, os.X_OK)):
        raise RuntimeError(f"pqsb-script-check not found/executable at {path}")
    return path


def resolve_lake_bin(explicit=None):
    if explicit is not None:
        path = os.path.abspath(explicit)
        if os.path.isfile(path) and os.access(path, os.X_OK):
            return path
        raise RuntimeError(f"lake not found/executable at {path}")
    # Check local repo .elan toolchain first, then PATH
    local_tc = os.path.join(REPO_ROOT, ".elan", "toolchains", "leanprover--lean4---v4.36.0", "bin", "lake")
    if os.path.isfile(local_tc) and os.access(local_tc, os.X_OK):
        return local_tc
    found = shutil.which("lake")
    if found:
        return os.path.abspath(found)
    raise RuntimeError("lake binary not found (install Lean toolchain or pass --lake-bin)")


def validate_spend_record(spk_hex, amount_sat, tx_hex, input_index):
    """Strict fail-closed validation of spend-record fields."""
    if not isinstance(spk_hex, str) or len(spk_hex) == 0 or len(spk_hex) % 2 != 0 or not _HEX_RE.match(spk_hex):
        raise ValueError(f"invalid scriptPubKey hex: {spk_hex!r}")
    if not isinstance(tx_hex, str) or len(tx_hex) == 0 or len(tx_hex) % 2 != 0 or not _HEX_RE.match(tx_hex):
        raise ValueError(f"invalid tx hex: {tx_hex!r}")
    if isinstance(amount_sat, bool) or not isinstance(amount_sat, int) or amount_sat < 0 or amount_sat >= (1 << 64):
        raise ValueError(f"invalid amount_sat: {amount_sat!r}")
    if isinstance(input_index, bool) or not isinstance(input_index, int) or input_index < 0:
        raise ValueError(f"invalid input_index: {input_index!r}")
    return f"{spk_hex} {amount_sat} {tx_hex} {input_index}"


def run_verifier_batch(bin_path, args, records, timeout=90):
    """Execute batch verifier fail-closed (shell=False, strict line count & '0'/'1' check)."""
    if not (os.path.isfile(bin_path) and os.access(bin_path, os.X_OK)):
        raise RuntimeError(f"verifier binary missing or not executable: {bin_path}")
    if not records:
        raise ValueError("run_verifier_batch called with empty record list")
    lines = [validate_spend_record(spk, amt, tx, idx) for (_, spk, amt, tx, idx) in records]
    payload = "\n".join(lines) + "\n"
    proc = subprocess.run(
        [bin_path, *args],
        input=payload,
        capture_output=True,
        text=True,
        timeout=timeout,
        shell=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"{bin_path} {' '.join(args)} exited with {proc.returncode}:\n"
            f"stdout={proc.stdout[:500]!r}\nstderr={proc.stderr[:500]!r}"
        )
    out_lines = proc.stdout.splitlines()
    if len(out_lines) != len(records):
        raise RuntimeError(f"{bin_path} line count mismatch: expected {len(records)}, got {len(out_lines)}")
    results = []
    for i, tok in enumerate(out_lines):
        if tok not in ("0", "1"):
            raise RuntimeError(f"{bin_path} returned invalid token {tok!r} for vector {records[i][0]!r}")
        results.append(tok == "1")
    return results


def test_fail_closed_runner():
    """Self-test that the chaos runner fails closed on missing/crashing/'?'/truncated binaries & bad inputs."""
    # 1. Missing binary
    try:
        run_verifier_batch("/nonexistent/pqsb_missing_bin", [], [("v", "51", 1, "00", 0)])
        raise AssertionError("expected RuntimeError on missing binary")
    except RuntimeError:
        pass

    # 2. Malformed spend-record fields
    for bad in [
        ("", 1, "00", 0),
        ("51 ", 1, "00", 0),
        ("51\n51", 1, "00", 0),
        ("515\n", 1, "00", 0),
        ("51", 1, "000\n", 0),
        ("5", 1, "00", 0),
        ("gg", 1, "00", 0),
        ("51", -1, "00", 0),
        ("51", 1 << 64, "00", 0),
        ("51", True, "00", 0),
        ("51", 1, "", 0),
        ("51", 1, "00", -1),
        ("51", 1, "00", False),
    ]:
        try:
            validate_spend_record(*bad)
            raise AssertionError(f"expected ValueError on {bad!r}")
        except ValueError:
            pass

    # 3. '?' output, non-zero exit, and line-count mismatch inside tempfile.TemporaryDirectory()
    sh_bin = shutil.which("sh") or "/bin/sh"
    with tempfile.TemporaryDirectory() as tmpdir:
        for idx, body in enumerate(["echo '?'", "exit 2", "true"]):
            script_path = os.path.join(tmpdir, f"fake_{idx}.sh")
            with open(script_path, "w") as f:
                f.write(f"#!{sh_bin}\n{body}\n")
            os.chmod(script_path, 0o755)
            try:
                run_verifier_batch(script_path, [], [("v", "51", 1, "00", 0)], timeout=5)
                raise AssertionError(f"expected RuntimeError on fake script {body!r}")
            except RuntimeError:
                pass


def _expect_raises(expected, call, what, match=""):
    try:
        call()
    except expected as exc:
        if match in str(exc):
            return
        raise AssertionError(f"unexpected {expected.__name__} on {what}: {exc}") from exc
    raise AssertionError(f"expected {expected.__name__} on {what}")


def test_fail_closed_parsers():
    """Emitter and mutant-runner output outside the strict record protocol fails, as does a failed control."""
    if decode_emitted_script(b"00ff\n", "emitter") != b"\x00\xff":
        raise AssertionError("decode_emitted_script misread well-formed output")
    for bad in [b"", b"\n", b"00ff", b"00 ff\n", b"00ff \n", b" 00ff\n", b"00\tff\n", b"00ff\r\n", b"00f\n",
                b"00FF\n", b"00fg\n", b"00ff\n\n", b"00ff\n51\n", b"00ff\nerror\n"]:
        _expect_raises(RuntimeError, lambda: decode_emitted_script(bad, "emitter"), f"emitter output {bad!r}")

    labels = ["control", "m1"]
    if parse_mutant_records(b"m1 51\ncontrol 00ff\n", labels) != {"control": b"\x00\xff", "m1": b"\x51"}:
        raise AssertionError("parse_mutant_records misread well-formed output")
    for bad in [
        b"",
        b"control 00ff\n",
        b"control 00ff\nm1 51",
        b"control 00ff\nm1 51\nm1 51\n",
        b"control 00ff\ncontrol 00ff\nm1 51\n",
        b"control 00ff\nm1 51\nm2 51\n",
        b"control 00ff\nm1 51\nerror: mutant failed\n",
        b"control 00ff\nm1 51\n\n",
        b"\ncontrol 00ff\nm1 51\n",
        b"control 00 ff\nm1 51\n",
        b"control  00ff\nm1 51\n",
        b" control 00ff\nm1 51\n",
        b"control 00ff \nm1 51\n",
        b"control 00ff\r\nm1 51\r\n",
        b"control 00f\nm1 51\n",
        b"control 00FF\nm1 51\n",
        b"control\nm1 51\n",
        b"control \nm1 51\n",
    ]:
        _expect_raises(RuntimeError, lambda: parse_mutant_records(bad, labels), f"mutant runner output {bad!r}")

    _expect_raises(RuntimeError, lambda: require(False, "control"), "a failed control check", "control check failed")


def test_archive_control_mismatch(qsb_verify, lake_bin):
    """A tampered archive, and an emitter that disagrees with the archive, stop the mutation suites."""
    sh_bin = shutil.which("sh") or "/bin/sh"
    with tempfile.TemporaryDirectory() as tmpdir:
        with open(os.path.join(MAINNET_DIR, "legacy-124-1-funding.hex")) as f:
            funding_hex = f.read().strip()
        spk_hex = _load_mainnet_legacy124()[1].hex()
        if funding_hex.count(spk_hex) != 1:
            raise AssertionError("mainnet/legacy-124-1 scriptPubKey must occur once in its funding transaction")
        last_opcode = bytes([bytes.fromhex(spk_hex)[-1] ^ 0x01]).hex()
        with open(os.path.join(tmpdir, "legacy-124-1-funding.hex"), "w") as f:
            f.write(funding_hex.replace(spk_hex, spk_hex[:-2] + last_opcode) + "\n")
        shutil.copy(os.path.join(MAINNET_DIR, "legacy-124-1-spend.hex"), tmpdir)
        _expect_raises(
            RuntimeError,
            lambda: _load_mainnet_legacy124(tmpdir),
            "a tampered legacy-124-1 archive",
            "control check failed: mainnet/legacy-124-1 scriptPubKey",
        )

        wrong_emitter = os.path.join(tmpdir, "wrong_emitter.sh")
        with open(wrong_emitter, "w") as f:
            f.write(f"#!{sh_bin}\necho 0051\n")
        os.chmod(wrong_emitter, 0o755)
        for suite in (run_mutation_suite, run_legacy_mutation_suite):
            _expect_raises(
                RuntimeError,
                lambda: suite(qsb_verify, wrong_emitter, lake_bin),
                f"{suite.__name__} with an emitter that disagrees with the archive",
                "control check failed: --emit-",
            )


# ---------------------------------------------------------------------------
# Consensus sighash & transaction builders (test-vector synthesis only)
# ---------------------------------------------------------------------------


def full_bip143_digest(tx, index, script_code, amount, hash_type):
    base_type = hash_type & 0x1F
    anyone_can_pay = (hash_type & 0x80) != 0
    zero32 = b"\x00" * 32
    hash_prevouts = zero32 if anyone_can_pay else sha256d(b"".join(x.outpoint() for x in tx.inputs))
    hash_sequence = (
        zero32
        if (anyone_can_pay or base_type in (2, 3))
        else sha256d(b"".join(struct.pack("<I", x.sequence) for x in tx.inputs))
    )
    if base_type not in (2, 3):
        hash_outputs = sha256d(tx.outputs_bytes())
    elif base_type == 3 and index < len(tx.outputs):
        v, spk = tx.outputs[index]
        hash_outputs = sha256d(struct.pack("<q", v) + varint(len(spk)) + spk)
    else:
        hash_outputs = zero32
    inp = tx.inputs[index]
    pre = (
        struct.pack("<i", tx.version)
        + hash_prevouts
        + hash_sequence
        + inp.outpoint()
        + varint(len(script_code))
        + script_code
        + struct.pack("<QI", amount, inp.sequence)
        + hash_outputs
        + struct.pack("<II", tx.locktime, hash_type)
    )
    return int.from_bytes(sha256d(pre), "big")


def full_legacy_digest(tx, index, script_code, hash_type):
    base_type = hash_type & 0x1F
    anyone_can_pay = (hash_type & 0x80) != 0
    if base_type == 3 and index >= len(tx.outputs):
        return 1 << 248  # Bitcoin Core uint256::ONE = 0x01 || 0x00*31
    buf = bytearray(struct.pack("<i", tx.version))
    if anyone_can_pay:
        buf += varint(1)
        inp = tx.inputs[index]
        buf += inp.outpoint() + varint(len(script_code)) + script_code + struct.pack("<I", inp.sequence)
    else:
        buf += varint(len(tx.inputs))
        for k, inp in enumerate(tx.inputs):
            code = script_code if k == index else b""
            seq = 0 if (k != index and base_type in (2, 3)) else inp.sequence
            buf += inp.outpoint() + varint(len(code)) + code + struct.pack("<I", seq)
    if base_type == 2:
        buf += varint(0)
    elif base_type == 3:
        buf += varint(index + 1)
        for _ in range(index):
            buf += struct.pack("<Q", 0xFFFFFFFFFFFFFFFF) + varint(0)
        v, spk = tx.outputs[index]
        buf += struct.pack("<q", v) + varint(len(spk)) + spk
    else:
        buf += varint(len(tx.outputs)) + tx.outputs_bytes()
    buf += struct.pack("<II", tx.locktime, hash_type)
    return int.from_bytes(sha256d(bytes(buf)), "big")


def make_p2wsh_spend(witness_script, witness_args, amount=100_000, n_inputs=1, n_outputs=1, input_index=0):
    tx = Tx(version=2, locktime=0)
    for k in range(n_inputs):
        tx.inputs.append(Input(f"{(k + 1):02x}" * 32, k, sequence=0xFFFFFFFF - k))
    for k in range(n_outputs):
        tx.outputs.append((1000 + k, b"\x51"))
    spk = b"\x00\x20" + hashlib.sha256(witness_script).digest()
    tx.inputs[input_index].witness = list(witness_args) + [witness_script]
    return spk, amount, tx


def make_legacy_spend(script_pub_key, script_sig, amount=100_000, n_inputs=1, n_outputs=1, input_index=0):
    tx = Tx(version=1, locktime=0)
    for k in range(n_inputs):
        ss = script_sig if k == input_index else b""
        tx.inputs.append(Input(f"{(k + 1):02x}" * 32, k, sequence=0xFFFFFFFF - k, script_sig=ss))
    for k in range(n_outputs):
        tx.outputs.append((1000 + k, b"\x51"))
    return script_pub_key, amount, tx


def push_raw(data):
    """Encode data push up to >520B (using OP_PUSHDATA2 for 256..65535B) to test push-size rejections."""
    n = len(data)
    if n <= MAX_PUSH:
        return push(data)
    return bytes([OP_PUSHDATA2]) + n.to_bytes(2, "little") + data


def _bare_legacy_lock(D, t, pub, scoms, coms):
    lock = object.__new__(legacy_four.Lock)
    lock.D, lock.t = tuple(D), tuple(t)
    lock.scoms = [list(v) for v in scoms]
    lock.Ns = tuple(len(v) for v in scoms)
    lock.coms = list(coms)
    lock.K = len(coms)
    lock.J = legacy.dummy_signatures(lock.K)
    lock.pub = pub
    lock.build()
    return lock


def _load_mainnet_legacy124(mainnet_dir=MAINNET_DIR):
    with open(os.path.join(mainnet_dir, "legacy-124-1-funding.hex")) as f:
        ftx = parse_tx(bytes.fromhex(f.read().strip()))
    with open(os.path.join(mainnet_dir, "legacy-124-1-spend.hex")) as f:
        shex = f.read().strip()
    stx = parse_tx(bytes.fromhex(shex))
    amt, spk = ftx.outputs[stx.inputs[0].vout]
    D, t, K, Ns = legacy_four.LEVELS[124]
    pushes = [
        pv
        for o, pv in ((o, push_value(o, it)) for o, it in parse_script(spk))
        if pv is not None and 0x01 <= o <= 0x4B and len(pv) in (9, 20, 33)
    ]
    pub, rest = pushes[0], pushes[1:]
    require(len(pub) == 33 and len(rest) == sum(Ns) + 2 * K, "len(pub) == 33 and len(rest) == sum(Ns) + 2 * K")
    scoms = [None] * 4
    at = 0
    for i in (0, 3, 2, 1):
        scoms[i] = list(reversed(rest[at : at + Ns[i]]))
        at += Ns[i]
    pairs = rest[at:]
    dummies = list(reversed(pairs[0::2]))
    coms = list(reversed(pairs[1::2]))
    require(dummies == legacy.dummy_signatures(K), "mainnet/legacy-124-1: unexpected dummy signatures")
    lock = _bare_legacy_lock(D, t, pub, scoms, coms)
    require(lock.script == spk, "mainnet/legacy-124-1 scriptPubKey must equal Lock._layout of its own literals")
    stack = [push_value(o, it) for o, it in parse_script(stx.inputs[0].script_sig)]
    labels = lock.witness_labels()
    require(len(stack) == len(labels) == 57, "len(stack) == len(labels) == 57")
    pos = {lbl: idx for idx, lbl in enumerate(labels)}
    picks = [scoms[i].index(hashlib.sha1(stack[pos[("S", i)]]).digest()) for i in range(4)]
    subs = []
    for i in (1, 2, 3):
        slot_ents = []
        for k in range(t[i - 1]):
            op_val = stack[pos[("open", i, k)]]
            if i == 1:
                c = hash160(hashlib.sha256(op_val).digest())
            elif i == 2:
                c = hash160(op_val)
            else:
                c = hashlib.new("ripemd160", op_val).digest()
            slot_ents.append(coms.index(c) + 1)
        subs.append(slot_ents)
    return lock, spk, amt, shex, stack, pos, {"pick": picks, "subs": subs}


# ---------------------------------------------------------------------------
# Part 1: Adversarial & Seeded Randomized Differential Fuzz Corpus
# ---------------------------------------------------------------------------


def build_chaos_corpus(seed=20261207):
    """Build deterministic adversarial + seeded randomized spend records.

    Returns `(records, category_counts, pinned_expectations)` where:
      - `records`: list of `(name, spk_hex, amount_sat, tx_hex, input_index)`
      - `category_counts`: dict mapping category -> count
      - `pinned_expectations`: dict mapping `name -> expected_bool` for targeted regression invariants
    """
    rng = random.Random(seed)
    records = []
    cat_counts = {}
    pinned = {}

    def add_raw(cat, name, spk_bytes, amt, raw_tx_bytes, idx=0, expected=None):
        full_name = f"{cat}/{name}"
        records.append((full_name, spk_bytes.hex(), amt, raw_tx_bytes.hex(), idx))
        cat_counts[cat] = cat_counts.get(cat, 0) + 1
        if expected is not None:
            pinned[full_name] = expected

    def add(cat, name, spk_bytes, amt, tx_obj, idx=0, expected=None):
        add_raw(cat, name, spk_bytes, amt, tx_obj.serialize(), idx=idx, expected=expected)

    # Key fixtures: sk_even=1 -> G (even y), sk_odd=N-1 -> -G (odd y), sk2=2 -> 2G
    sk_even = 1
    pt_even = ecc.mul(sk_even)
    require((pt_even[1] & 1) == 0, "(pt_even[1] & 1) == 0")
    sk_odd = ecc.N - 1
    pt_odd = ecc.mul(sk_odd)
    require((pt_odd[1] & 1) == 1, "(pt_odd[1] & 1) == 1")
    sk_two = 2
    pt_two = ecc.mul(sk_two)

    pub_comp_even = ecc.compress(pt_even)
    pub_comp_odd = ecc.compress(pt_odd)
    pub_uncomp_even = b"\x04" + pt_even[0].to_bytes(32, "big") + pt_even[1].to_bytes(32, "big")
    pub_uncomp_odd = b"\x04" + pt_odd[0].to_bytes(32, "big") + pt_odd[1].to_bytes(32, "big")
    pub_hyb06_even_ok = b"\x06" + pt_even[0].to_bytes(32, "big") + pt_even[1].to_bytes(32, "big")
    pub_hyb07_even_bad = b"\x07" + pt_even[0].to_bytes(32, "big") + pt_even[1].to_bytes(32, "big")
    pub_hyb07_odd_ok = b"\x07" + pt_odd[0].to_bytes(32, "big") + pt_odd[1].to_bytes(32, "big")
    pub_hyb06_odd_bad = b"\x06" + pt_odd[0].to_bytes(32, "big") + pt_odd[1].to_bytes(32, "big")

    # Find a guaranteed off-curve x < P (where x^3 + 7 is a quadratic non-residue mod P)
    off_curve_x = None
    for cand_x in range(1, 50):
        if ecc.lift_x(cand_x, False) is None:
            off_curve_x = cand_x
            break
    require(off_curve_x is not None, "off_curve_x is not None")

    # =========================================================================
    # Category 1: Pubkey encoding attacks (SegWit v0 & Legacy x 4 check forms)
    # =========================================================================
    pubkey_cases = [
        ("comp_02_valid", pub_comp_even, sk_even, True),
        ("comp_03_valid", pub_comp_odd, sk_odd, True),
        ("uncomp_04_even_valid", pub_uncomp_even, sk_even, True),
        ("uncomp_04_odd_valid", pub_uncomp_odd, sk_odd, True),
        ("hybrid_06_even_valid", pub_hyb06_even_ok, sk_even, True),
        ("hybrid_07_even_wrong_parity", pub_hyb07_even_bad, sk_even, False),
        ("hybrid_07_odd_valid", pub_hyb07_odd_ok, sk_odd, True),
        ("hybrid_06_odd_wrong_parity", pub_hyb06_odd_bad, sk_odd, False),
        ("off_curve_33b_02", b"\x02" + off_curve_x.to_bytes(32, "big"), sk_even, False),
        ("off_curve_33b_03", b"\x03" + off_curve_x.to_bytes(32, "big"), sk_even, False),
        ("off_curve_65b_04", b"\x04" + pt_even[0].to_bytes(32, "big") + ((pt_even[1] + 1) % ecc.P).to_bytes(32, "big"), sk_even, False),
        ("x_eq_p_33b", b"\x02" + ecc.P.to_bytes(32, "big"), sk_even, False),
        ("x_gt_p_33b", b"\x03" + (b"\xff" * 32), sk_even, False),
        ("x_eq_p_65b", b"\x04" + ecc.P.to_bytes(32, "big") + pt_even[1].to_bytes(32, "big"), sk_even, False),
        ("y_eq_p_65b", b"\x04" + pt_even[0].to_bytes(32, "big") + ecc.P.to_bytes(32, "big"), sk_even, False),
        ("point_at_inf_33b_zeros", b"\x00" * 33, sk_even, False),
        ("point_at_inf_65b_04_zeros", b"\x04" + (b"\x00" * 64), sk_even, False),
        ("hash_20b", b"\x11" * 20, sk_even, False),
        ("hash_32b", b"\x22" * 32, sk_even, False),
        ("fake_0x30_33b", b"\x30" + pt_even[0].to_bytes(32, "big"), sk_even, False),
        ("fake_0x30_65b", b"\x30" + pt_even[0].to_bytes(32, "big") + pt_even[1].to_bytes(32, "big"), sk_even, False),
        ("fake_0x05_65b", b"\x05" + pt_even[0].to_bytes(32, "big") + pt_even[1].to_bytes(32, "big"), sk_even, False),
        ("empty_pubkey", b"", sk_even, False),
    ]
    for pname, pbytes, sk_use, is_valid_pk in pubkey_cases:
        for form_name, tail, is_msig, expect in [
            ("checksig", bytes([OP_CHECKSIG]), False, is_valid_pk),
            ("checksig_not", bytes([OP_CHECKSIG, OP_NOT]), False, not is_valid_pk),
            ("checksigverify", bytes([OP_CHECKSIGVERIFY, OP_1]), False, is_valid_pk),
            ("checkmultisigverify", bytes([OP_1, OP_CHECKMULTISIGVERIFY, OP_1]), True, is_valid_pk),
        ]:
            ws = (bytes([OP_1]) + push(pbytes) + tail) if is_msig else (push(pbytes) + tail)
            # SegWit v0
            init_wit = [b"", b""] if is_msig else [b""]
            spk, amt, tx = make_p2wsh_spend(ws, init_wit)
            z = full_bip143_digest(tx, 0, ws, amt, 0x01)
            r, s = ecc.sign(sk_use, z)
            sig = ecc.der(r, s, 0x01)
            tx.inputs[0].witness = ([b"", sig] if is_msig else [sig]) + [ws]
            add("1_pubkey", f"sw_{pname}_{form_name}", spk, amt, tx, expected=expect)

            # Bare Legacy
            _, amt_l, tx_l = make_legacy_spend(ws, b"")
            z_l = full_legacy_digest(tx_l, 0, ws, 0x01)
            rl, sl = ecc.sign(sk_use, z_l)
            sig_l = ecc.der(rl, sl, 0x01)
            tx_l.inputs[0].script_sig = (bytes([OP_0]) + push(sig_l)) if is_msig else push(sig_l)
            add("1_pubkey", f"leg_{pname}_{form_name}", ws, amt_l, tx_l, expected=expect)

    # =========================================================================
    # Category 2: DER & ECDSA boundary attacks (DERSIG ON, NULLFAIL OFF)
    # =========================================================================
    # (name, builder(sk, z) -> sig_bytes, strict_der_or_empty, ecdsa_valid)
    der_cases = [
        ("valid_low_s", lambda sk, z: ecc.der(*ecc.sign(sk, z), 0x01), True, True),
        ("valid_high_s", lambda sk, z: (lambda r, s: ecc.der(r, ecc.N - s, 0x01))(*ecc.sign(sk, z)), True, True),
        ("empty_sig", lambda sk, z: b"", True, False),
        ("r_eq_0_strict", lambda sk, z: b"\x30\x06\x02\x01\x00\x02\x01\x01\x01", True, False),
        ("s_eq_0_strict", lambda sk, z: b"\x30\x06\x02\x01\x01\x02\x01\x00\x01", True, False),
        ("r_eq_q", lambda sk, z: ecc.der(ecc.N, 1, 0x01), True, False),
        ("r_eq_q_plus_1", lambda sk, z: ecc.der(ecc.N + 1, 1, 0x01), True, False),
        ("r_34b_2pow264", lambda sk, z: ecc.der(1 << 264, 1, 0x01), True, False),
        ("s_eq_q", lambda sk, z: ecc.der(1, ecc.N, 0x01), True, False),
        ("s_eq_q_plus_1", lambda sk, z: ecc.der(1, ecc.N + 1, 0x01), True, False),
        ("max_73b_strict_der", lambda sk, z: ecc.der((1 << 255) + 1, (1 << 255) + 1, 0x01), True, False),
        ("over_max_74b_der", lambda sk, z: ecc.der((1 << 263) + 1, (1 << 255) + 1, 0x01), False, False),
        ("r_extra_leading_00", lambda sk, z: b"\x30\x07\x02\x02\x00\x01\x02\x01\x01\x01", False, False),
        ("s_extra_leading_00", lambda sk, z: b"\x30\x07\x02\x01\x01\x02\x02\x00\x01\x01", False, False),
        ("r_double_zero_0000", lambda sk, z: b"\x30\x07\x02\x02\x00\x00\x02\x01\x01\x01", False, False),
        ("r_missing_00_highbit", lambda sk, z: b"\x30\x06\x02\x01\x80\x02\x01\x01\x01", False, False),
        ("s_missing_00_highbit", lambda sk, z: b"\x30\x06\x02\x01\x01\x02\x01\x80\x01", False, False),
        ("r_zero_len", lambda sk, z: b"\x30\x05\x02\x00\x02\x01\x01\x01", False, False),
        ("s_zero_len", lambda sk, z: b"\x30\x05\x02\x01\x01\x02\x00\x01", False, False),
        ("truncated_8b", lambda sk, z: b"\x30\x05\x02\x01\x01\x02\x01\x01", False, False),
        ("wrong_seq_tag_0x31", lambda sk, z: b"\x31\x06\x02\x01\x01\x02\x01\x01\x01", False, False),
        ("wrong_r_tag_0x03", lambda sk, z: b"\x30\x06\x03\x01\x01\x02\x01\x01\x01", False, False),
        ("wrong_s_tag_0x03", lambda sk, z: b"\x30\x06\x02\x01\x01\x03\x01\x01\x01", False, False),
        ("wrong_outer_len_plus1", lambda sk, z: b"\x30\x07\x02\x01\x01\x02\x01\x01\x01", False, False),
        ("wrong_outer_len_minus1", lambda sk, z: b"\x30\x05\x02\x01\x01\x02\x01\x01\x01", False, False),
        ("trailing_byte_after_s", lambda sk, z: ecc.der(*ecc.sign(sk, z), 0x01) + b"\x01", False, False),
    ]
    for dname, mk_sig, no_abort, ecdsa_ok in der_cases:
        for op_label, tail, exp in [
            ("checksig", bytes([OP_CHECKSIG]), no_abort and ecdsa_ok),
            ("checksig_not", bytes([OP_CHECKSIG, OP_NOT]), no_abort and (not ecdsa_ok)),
        ]:
            ws = push(pub_comp_even) + tail
            spk, amt, tx = make_p2wsh_spend(ws, [b""])
            z = full_bip143_digest(tx, 0, ws, amt, 0x01)
            tx.inputs[0].witness[0] = mk_sig(sk_even, z)
            add("2_der_ecdsa", f"sw_{dname}_{op_label}", spk, amt, tx, expected=exp)

            _, amt_l, tx_l = make_legacy_spend(ws, b"")
            z_l = full_legacy_digest(tx_l, 0, ws, 0x01)
            tx_l.inputs[0].script_sig = push(mk_sig(sk_even, z_l))
            add("2_der_ecdsa", f"leg_{dname}_{op_label}", ws, amt_l, tx_l, expected=exp)

    # =========================================================================
    # Category 3: Full 256-byte SignatureHash + multiple OP_CODESEPARATORs
    # =========================================================================
    corner_hts = [0x00, 0x01, 0x02, 0x03, 0x04, 0x20, 0x23, 0x7F, 0x80, 0x81, 0x82, 0x83, 0xE3, 0xFF]
    ws_cs = push(pub_comp_even) + bytes([OP_CHECKSIG])
    for ht in corner_hts:
        # Multi-input (3 inputs), multi-output (2 outputs): spend input 2 (out-of-range for SIGHASH_SINGLE -> 2 >= 2!)
        spk, amt, tx = make_p2wsh_spend(ws_cs, [b""], amount=250_000, n_inputs=3, n_outputs=2, input_index=2)
        tx.locktime = 500_000
        z = full_bip143_digest(tx, 2, ws_cs, amt, ht)
        r, s = ecc.sign(sk_even, z)
        tx.inputs[2].witness[0] = ecc.der(r, s, ht)
        add("3_sighash", f"sw_corner_in2_out2_0x{ht:02x}", spk, amt, tx, idx=2, expected=True)

        _, amt_l, tx_l = make_legacy_spend(ws_cs, b"", amount=250_000, n_inputs=3, n_outputs=2, input_index=2)
        tx_l.locktime = 500_000
        z_l = full_legacy_digest(tx_l, 2, ws_cs, ht)
        rl, sl = ecc.sign(sk_even, z_l)
        tx_l.inputs[2].script_sig = push(ecc.der(rl, sl, ht))
        add("3_sighash", f"leg_corner_in2_out2_0x{ht:02x}", ws_cs, amt_l, tx_l, idx=2, expected=True)

        # Also test wrong digest on SIGHASH_SINGLE bug bytes (0x03, 0x23, 0x83, 0xe3)
        if (ht & 0x1F) == 3:
            rw, sw = ecc.sign(sk_even, 0)  # zero32 instead of uint256::ONE must fail in Legacy!
            _, amt_w, tx_w = make_legacy_spend(
                ws_cs, push(ecc.der(rw, sw, ht)), amount=250_000, n_inputs=3, n_outputs=2, input_index=2
            )
            add("3_sighash", f"leg_single_bug_wrong_zero_0x{ht:02x}", ws_cs, amt_w, tx_w, idx=2, expected=False)

    # Stratified sweep covering all 256 sighash byte values (128 BIP 143 + 128 Legacy, plus all 14 corners in both)
    for ht in range(256):
        in_idx = ht % 3
        n_out = 1 + (ht % 2)  # when in_idx >= n_out and ht&0x1f==3, hits SIGHASH_SINGLE bug!
        if ht % 2 == 0:
            spk, amt, tx = make_p2wsh_spend(ws_cs, [b""], n_inputs=3, n_outputs=n_out, input_index=in_idx)
            tx.version = -1 if (ht & 0x40) else 2
            z = full_bip143_digest(tx, in_idx, ws_cs, amt, ht)
            r, s = ecc.sign(sk_even, z)
            tx.inputs[in_idx].witness[0] = ecc.der(r, s, ht)
            add("3_sighash", f"sweep256_bip143_0x{ht:02x}", spk, amt, tx, idx=in_idx, expected=True)
        else:
            _, amt_l, tx_l = make_legacy_spend(ws_cs, b"", n_inputs=3, n_outputs=n_out, input_index=in_idx)
            tx_l.version = -1 if (ht & 0x40) else 1
            z_l = full_legacy_digest(tx_l, in_idx, ws_cs, ht)
            rl, sl = ecc.sign(sk_even, z_l)
            tx_l.inputs[in_idx].script_sig = push(ecc.der(rl, sl, ht))
            add("3_sighash", f"sweep256_legacy_0x{ht:02x}", ws_cs, amt_l, tx_l, idx=in_idx, expected=True)

    # Multiple OP_CODESEPARATORs + unexecuted OP_CODESEPARATOR + 0xab inside push data:
    # Script: OP_CODESEPARATOR OP_0 OP_IF OP_CODESEPARATOR OP_ENDIF <0xab*3> OP_DROP <pub1> OP_CHECKSIGVERIFY OP_CODESEPARATOR <pub2> OP_CHECKSIG
    sep1_tail = (
        bytes([OP_0, OP_IF, OP_CODESEPARATOR, OP_ENDIF])
        + push(b"\xab\xab\xab")
        + bytes([OP_DROP])
        + push(pub_comp_even)
        + bytes([OP_CHECKSIGVERIFY, OP_CODESEPARATOR])
        + push(pub_comp_odd)
        + bytes([OP_CHECKSIG])
    )
    multi_sep_script = bytes([OP_CODESEPARATOR]) + sep1_tail
    sep2_tail = push(pub_comp_odd) + bytes([OP_CHECKSIG])

    # SegWit v0: sig1 signs sep1_tail WITH later OP_CODESEPARATORs intact (NOT stripped!)
    spk, amt, tx = make_p2wsh_spend(multi_sep_script, [b"", b""])
    z1_sw = full_bip143_digest(tx, 0, sep1_tail, amt, 0x01)
    z2_sw = full_bip143_digest(tx, 0, sep2_tail, amt, 0x01)
    tx.inputs[0].witness = [
        ecc.der(*ecc.sign(sk_odd, z2_sw), 0x01),
        ecc.der(*ecc.sign(sk_even, z1_sw), 0x01),
        multi_sep_script,
    ]
    add("3_sighash", "sw_multi_codesep_unstripped_pass", spk, amt, tx, expected=True)

    # SegWit v0 negative control: if sig1 wrongly stripped later OP_CODESEPARATORs in BIP 143, it MUST FAIL!
    spk_b, amt_b, tx_b = make_p2wsh_spend(multi_sep_script, [b"", b""])
    z1_sw_wrong = full_bip143_digest(tx_b, 0, strip_separators(sep1_tail), amt_b, 0x01)
    tx_b.inputs[0].witness = [
        ecc.der(*ecc.sign(sk_odd, z2_sw), 0x01),
        ecc.der(*ecc.sign(sk_even, z1_sw_wrong), 0x01),
        multi_sep_script,
    ]
    add("3_sighash", "sw_multi_codesep_stripped_must_fail", spk_b, amt_b, tx_b, expected=False)

    # Legacy: sig1 signs strip_separators(sep1_tail) (later OP_CODESEPARATORs ARE stripped, 0xab in push data kept!)
    _, amt_l, tx_l = make_legacy_spend(multi_sep_script, b"")
    z1_leg = full_legacy_digest(tx_l, 0, strip_separators(sep1_tail), 0x01)
    z2_leg = full_legacy_digest(tx_l, 0, strip_separators(sep2_tail), 0x01)
    tx_l.inputs[0].script_sig = push(ecc.der(*ecc.sign(sk_odd, z2_leg), 0x01)) + push(
        ecc.der(*ecc.sign(sk_even, z1_leg), 0x01)
    )
    add("3_sighash", "leg_multi_codesep_stripped_pass", multi_sep_script, amt_l, tx_l, expected=True)

    # Legacy negative control: if sig1 did NOT strip later OP_CODESEPARATORs, it MUST FAIL!
    _, amt_lb, tx_lb = make_legacy_spend(multi_sep_script, b"")
    z1_leg_wrong = full_legacy_digest(tx_lb, 0, sep1_tail, 0x01)
    tx_lb.inputs[0].script_sig = push(ecc.der(*ecc.sign(sk_odd, z2_leg), 0x01)) + push(
        ecc.der(*ecc.sign(sk_even, z1_leg_wrong), 0x01)
    )
    add("3_sighash", "leg_multi_codesep_unstripped_must_fail", multi_sep_script, amt_lb, tx_lb, expected=False)

    # =========================================================================
    # Category 4: FindAndDelete & OP_CHECKMULTISIG[VERIFY] attacks
    # =========================================================================
    # 4a. FindAndDelete on 71/72B valid sig (single & consecutive duplicate literal pushes)
    spk_after_del = bytes([OP_DROP, OP_DROP]) + push(pub_comp_even) + bytes([OP_CHECKSIG])
    _, amt_fd, tx_fd = make_legacy_spend(b"", b"")
    z_fd = full_legacy_digest(tx_fd, 0, spk_after_del, 0x01)
    sig_fd = ecc.der(*ecc.sign(sk_even, z_fd), 0x01)
    spk_dup_sig = push(sig_fd) + push(sig_fd) + spk_after_del
    tx_fd.inputs[0].script_sig = push(sig_fd)
    add("4_find_and_delete", "leg_consecutive_dup_72b_sig_deleted", spk_dup_sig, amt_fd, tx_fd, expected=True)

    # 4b. FindAndDelete on 9-byte minimal strict-DER dummy sig in 2-of-2 OP_CHECKMULTISIGVERIFY
    dummy_9b = b"\x30\x06\x02\x01\x01\x02\x01\x01\x01"
    # We also test 9B dummy inside OP_CHECKMULTISIG OP_NOT where sig1 verifies iff push(dummy_9b) was deleted!
    non_strict_probe = b"\x30\x07\x02\x02\x00\x01\x02\x01\x01\x01"
    spk_9b_after = bytes([OP_DROP]) + push(pub_comp_even) * 4 + bytes([OP_4, OP_CHECKMULTISIG, OP_NOT])
    spk_9b_full = push(dummy_9b) + spk_9b_after
    _, amt_9b, tx_9b = make_legacy_spend(spk_9b_full, b"")
    z_9b = full_legacy_digest(tx_9b, 0, spk_9b_after, 0x01)
    sig1_9b = ecc.der(*ecc.sign(sk_even, z_9b), 0x01)
    # Sigs top-to-bottom: [sig1_9b, non_strict_probe, dummy_9b]. Since dummy_9b IS deleted, sig1_9b matches pub1 ->
    # loop inspects non_strict_probe -> ABORTS (False)!
    tx_9b.inputs[0].script_sig = (
        bytes([OP_0]) + push(dummy_9b) + push(non_strict_probe) + push(sig1_9b) + bytes([OP_3])
    )
    add("4_find_and_delete", "leg_9b_dummy_deleted_aborts_via_oracle", spk_9b_full, amt_9b, tx_9b, expected=False)

    # 4c. Empty sig b"" deleting 1-byte OP_0 (0x00) in Legacy OP_CHECKMULTISIG (consensus-observable!)
    spk_emp_after = bytes([OP_DROP, OP_DROP]) + push(pub_comp_even) * 4 + bytes([OP_4, OP_CHECKMULTISIG, OP_NOT])
    spk_emp_full = (
        bytes([OP_0, OP_DROP])
        + push(non_strict_probe)
        + bytes([OP_DROP])
        + push(pub_comp_even) * 4
        + bytes([OP_4, OP_CHECKMULTISIG, OP_NOT])
    )
    _, amt_e1, tx_e1 = make_legacy_spend(spk_emp_full, b"")
    sig1_e1 = ecc.der(*ecc.sign(sk_even, full_legacy_digest(tx_e1, 0, spk_emp_after, 0x01)), 0x01)
    tx_e1.inputs[0].script_sig = bytes([OP_0, OP_0]) + push(non_strict_probe) + push(sig1_e1) + bytes([OP_3])
    add("4_find_and_delete", "leg_empty_sig_deletes_op0_aborts_via_oracle", spk_emp_full, amt_e1, tx_e1, expected=False)

    # Control: if OP_0 were NOT deleted, signing against OP_0-retained scriptCode fails sig1 -> skips non_strict -> True!
    spk_emp_keep0 = bytes([OP_0]) + spk_emp_after
    _, amt_e2, tx_e2 = make_legacy_spend(spk_emp_full, b"")
    sig1_e2 = ecc.der(*ecc.sign(sk_even, full_legacy_digest(tx_e2, 0, spk_emp_keep0, 0x01)), 0x01)
    tx_e2.inputs[0].script_sig = bytes([OP_0, OP_0]) + push(non_strict_probe) + push(sig1_e2) + bytes([OP_3])
    add("4_find_and_delete", "leg_empty_sig_control_keep_op0_passes", spk_emp_full, amt_e2, tx_e2, expected=True)

    # 4d. Matching push(sig) bytes appearing INSIDE a larger push payload must NOT be deleted!
    # Put b"\xaa\xbb" + push(dummy_9b) + b"\xcc" as a single push payload; FindAndDelete(dummy_9b) must NOT touch it!
    embedded_payload = b"\xaa\xbb" + push(dummy_9b) + b"\xcc"
    spk_inside = push(embedded_payload) + bytes([OP_DROP]) + push(pub_comp_even) * 4 + bytes([OP_4, OP_CHECKMULTISIG, OP_NOT])
    _, amt_in, tx_in = make_legacy_spend(spk_inside, b"")
    # ScriptCode MUST still have embedded_payload intact -> sig1 verifies -> hits non_strict_probe -> aborts (False)!
    sig1_in = ecc.der(*ecc.sign(sk_even, full_legacy_digest(tx_in, 0, spk_inside, 0x01)), 0x01)
    tx_in.inputs[0].script_sig = (
        bytes([OP_0]) + push(dummy_9b) + push(non_strict_probe) + push(sig1_in) + bytes([OP_3])
    )
    add("4_find_and_delete", "leg_pattern_inside_push_payload_not_deleted", spk_inside, amt_in, tx_in, expected=False)

    # 4e. SegWit v0 does NOT run FindAndDelete (even when push(dummy_9b) literally appears in witnessScript!)
    ws_sw_nofd = push(dummy_9b) + bytes([OP_DROP]) + push(pub_comp_even) * 4 + bytes([OP_4, OP_CHECKMULTISIG, OP_NOT])
    spk_snf, amt_snf, tx_snf = make_p2wsh_spend(ws_sw_nofd, [b"", dummy_9b, non_strict_probe, b"", encode_num(3)])
    sig1_snf = ecc.der(*ecc.sign(sk_even, full_bip143_digest(tx_snf, 0, ws_sw_nofd, amt_snf, 0x01)), 0x01)
    tx_snf.inputs[0].witness = [b"", dummy_9b, non_strict_probe, sig1_snf, encode_num(3), ws_sw_nofd]
    add("4_find_and_delete", "sw_bip143_never_deletes_push", spk_snf, amt_snf, tx_snf, expected=False)

    # 4f. NULLDUMMY (b"" vs 0x00 vs 0x80), nk=0, nk=20, nk=21, ns>nk, nOpCount 201 vs 202 (+nk)
    ws_1of1 = bytes([OP_1]) + push(pub_comp_even) + bytes([OP_1, OP_CHECKMULTISIGVERIFY, OP_1])
    for dlabel, dbytes, dexp in [("empty_ok", b"", True), ("1b_0x00_fail", b"\x00", False), ("1b_0x80_fail", b"\x80", False)]:
        spk, amt, tx = make_p2wsh_spend(ws_1of1, [dbytes, b""])
        sig = ecc.der(*ecc.sign(sk_even, full_bip143_digest(tx, 0, ws_1of1, amt, 0x01)), 0x01)
        tx.inputs[0].witness = [dbytes, sig, ws_1of1]
        add("4_find_and_delete", f"sw_nulldummy_{dlabel}", spk, amt, tx, expected=dexp)

        _, amt_l, tx_l = make_legacy_spend(ws_1of1, b"")
        sig_l = ecc.der(*ecc.sign(sk_even, full_legacy_digest(tx_l, 0, ws_1of1, 0x01)), 0x01)
        tx_l.inputs[0].script_sig = push(dbytes) + push(sig_l)
        add("4_find_and_delete", f"leg_nulldummy_{dlabel}", ws_1of1, amt_l, tx_l, expected=dexp)

    # nk=0 (0-of-0 multisig passes with empty dummy!)
    ws_0of0 = bytes([OP_0, OP_0, OP_CHECKMULTISIGVERIFY, OP_1])
    spk, amt, tx = make_p2wsh_spend(ws_0of0, [b""])
    add("4_find_and_delete", "sw_msig_0_of_0_pass", spk, amt, tx, expected=True)

    # nk=20 passes (0-of-20 and 20-of-20), nk=21 fails, ns>nk (2-of-1) fails
    ws_0of20 = bytes([OP_0]) + push(pub_comp_even) * 20 + num(20) + bytes([OP_CHECKMULTISIGVERIFY, OP_1])
    spk, amt, tx = make_p2wsh_spend(ws_0of20, [b""])
    add("4_find_and_delete", "sw_msig_0_of_20_pass", spk, amt, tx, expected=True)

    ws_20of20 = num(20) + push(pub_comp_even) * 20 + num(20) + bytes([OP_CHECKMULTISIGVERIFY, OP_1])
    spk, amt, tx = make_p2wsh_spend(ws_20of20, [b""] * 21)
    sig20 = ecc.der(*ecc.sign(sk_even, full_bip143_digest(tx, 0, ws_20of20, amt, 0x01)), 0x01)
    tx.inputs[0].witness = [b""] + [sig20] * 20 + [ws_20of20]
    add("4_find_and_delete", "sw_msig_20_of_20_pass", spk, amt, tx, expected=True)

    ws_0of21 = bytes([OP_0]) + push(pub_comp_even) * 21 + num(21) + bytes([OP_CHECKMULTISIG])
    spk, amt, tx = make_p2wsh_spend(ws_0of21, [b""])
    add("4_find_and_delete", "sw_msig_nk_21_fail", spk, amt, tx, expected=False)

    ws_2of1 = bytes([OP_2]) + push(pub_comp_even) + bytes([OP_1, OP_CHECKMULTISIG])
    spk, amt, tx = make_p2wsh_spend(ws_2of1, [b"", b"", b""])
    add("4_find_and_delete", "sw_msig_ns_gt_nk_fail", spk, amt, tx, expected=False)

    # nOpCount boundary 201 vs 202 via OP_CHECKMULTISIG adding nk=20 (180 NOPs + 1 + 20 = 201 vs 181 NOPs = 202)
    for n_nops, exp in [(180, True), (181, False)]:
        ws_op = bytes([OP_NOP] * n_nops + [OP_0, OP_0]) + push(pub_comp_even) * 20 + num(20) + bytes([OP_CHECKMULTISIG])
        spk, amt, tx = make_p2wsh_spend(ws_op, [])
        add("4_find_and_delete", f"sw_msig_opcount_{n_nops + 21}", spk, amt, tx, expected=exp)

    # =========================================================================
    # Category 5: CScriptNum & stack / push / script limit attacks
    # =========================================================================
    # Non-minimal <=4B encodings accepted under VERIFY_ALL_PRE_TAPROOT
    for nm_label, nm_bytes, nm_val in [
        ("0x00", b"\x00", 0),
        ("0x80_neg0", b"\x80", 0),
        ("0x0000", b"\x00\x00", 0),
        ("0x0100", b"\x01\x00", 1),
        ("0x00000080_4b_neg0", b"\x00\x00\x00\x80", 0),
    ]:
        ws_nm = bytes([OP_1, OP_2]) + push(nm_bytes) + bytes([OP_PICK]) + num(2 if nm_val == 0 else 1) + bytes(
            [OP_EQUALVERIFY, OP_2DROP, OP_1]
        )
        spk, amt, tx = make_p2wsh_spend(ws_nm, [])
        add("5_cscriptnum_limits", f"sw_nonminimal_{nm_label}_pick_ok", spk, amt, tx, expected=True)

    # 5-byte inputs to OP_ROLL, OP_PICK, OP_MIN, OP_ADD, OP_SUB must fail
    five_b_one = b"\x01\x00\x00\x00\x00"
    for op_name, ws_5b in [
        ("op_roll", bytes([OP_1, OP_1]) + push(five_b_one) + bytes([OP_ROLL])),
        ("op_pick", bytes([OP_1, OP_1]) + push(five_b_one) + bytes([OP_PICK])),
        ("op_min", bytes([OP_1]) + push(five_b_one) + bytes([OP_MIN])),
        ("op_add", bytes([OP_1]) + push(five_b_one) + bytes([OP_ADD])),
        ("op_sub", bytes([OP_1]) + push(five_b_one) + bytes([OP_SUB])),
        ("op_not", push(five_b_one) + bytes([OP_NOT])),
    ]:
        spk, amt, tx = make_p2wsh_spend(ws_5b, [])
        add("5_cscriptnum_limits", f"sw_5b_input_{op_name}_fail", spk, amt, tx, expected=False)

    # OP_ADD(0x7fffffff, 1) -> 5-byte 0x0000008000: succeeds in castToBool / OP_IF / OP_EQUAL, fails in OP_ROLL / OP_MIN
    max_i32 = b"\xff\xff\xff\x7f"
    res_5b_2pow31 = b"\x00\x00\x00\x80\x00"
    for lbl, ws, exp in [
        ("overflow_5b_casttobool", push(max_i32) + bytes([OP_1, OP_ADD]), True),
        ("overflow_5b_op_if", push(max_i32) + bytes([OP_1, OP_ADD, OP_IF, OP_1, OP_ELSE, OP_0, OP_ENDIF]), True),
        ("overflow_5b_op_equal", push(max_i32) + bytes([OP_1, OP_ADD]) + push(res_5b_2pow31) + bytes([OP_EQUAL]), True),
        ("overflow_5b_op_roll_fail", bytes([OP_1]) + push(max_i32) + bytes([OP_1, OP_ADD, OP_ROLL]), False),
        ("overflow_5b_op_min_fail", push(max_i32) + bytes([OP_1, OP_ADD, OP_1, OP_MIN]), False),
    ]:
        spk, amt, tx = make_p2wsh_spend(ws, [])
        add("5_cscriptnum_limits", f"sw_{lbl}", spk, amt, tx, expected=exp)

    # castToBool on 5-byte negative zero 0x0000000080 (false!) vs 0x0100000000 (true!) vs 0x0000008000 (true!)
    for lbl, b5, exp in [
        ("5b_neg_zero_false", b"\x00\x00\x00\x00\x80", False),
        ("5b_pos_one_true", b"\x01\x00\x00\x00\x00", True),
        ("5b_2pow31_true", b"\x00\x00\x00\x80\x00", True),
    ]:
        spk, amt, tx = make_p2wsh_spend(push(b5), [])
        add("5_cscriptnum_limits", f"sw_casttobool_{lbl}", spk, amt, tx, expected=exp)
        ws_if = push(b5) + bytes([OP_IF, OP_1, OP_ELSE, OP_0, OP_ENDIF])
        spk2, amt2, tx2 = make_p2wsh_spend(ws_if, [])
        add("5_cscriptnum_limits", f"sw_if_{lbl}", spk2, amt2, tx2, expected=exp)

    # Negative & out-of-bounds OP_ROLL / OP_PICK indices (-1, -2147483647, OOB=2 on stack of 2)
    for op_lbl, op_b in [("roll", OP_ROLL), ("pick", OP_PICK)]:
        for idx_lbl, idx_b in [
            ("neg1", b"\x81"),
            ("neg_max_4b", b"\xff\xff\xff\xff"),
            ("oob_eq_depth", b"\x02"),
        ]:
            ws_oob = bytes([OP_1, OP_1]) + push(idx_b) + bytes([op_b])
            spk, amt, tx = make_p2wsh_spend(ws_oob, [])
            add("5_cscriptnum_limits", f"sw_{op_lbl}_{idx_lbl}_fail", spk, amt, tx, expected=False)

    # Stack depth 1000 vs 1001 (main + alt stack combined!)
    ss_900 = bytes([OP_1] * 900)
    spk_1000 = bytes([OP_TOALTSTACK] * 100 + [OP_1] * 100)  # 900 main + 100 alt = 1000 -> pass
    _, amt, tx_1000 = make_legacy_spend(spk_1000, ss_900)
    add("5_cscriptnum_limits", "leg_main_plus_alt_1000_pass", spk_1000, amt, tx_1000, expected=True)

    spk_1001 = bytes([OP_TOALTSTACK] * 100 + [OP_1] * 101)  # 901 main + 100 alt = 1001 -> fail
    _, amt, tx_1001 = make_legacy_spend(spk_1001, ss_900)
    add("5_cscriptnum_limits", "leg_main_plus_alt_1001_fail", spk_1001, amt, tx_1001, expected=False)

    # Push size 520 vs 521 (witness item, executed push, and unexecuted OP_IF push)
    for plen, exp in [(520, True), (521, False)]:
        spk, amt, tx = make_p2wsh_spend(bytes([OP_DROP, OP_1]), [b"\xaa" * plen])
        add("5_cscriptnum_limits", f"sw_witness_item_{plen}b", spk, amt, tx, expected=exp)

        rp = push_raw(b"\xbb" * plen)
        spk, amt, tx = make_p2wsh_spend(rp + bytes([OP_DROP, OP_1]), [])
        add("5_cscriptnum_limits", f"sw_exec_push_{plen}b", spk, amt, tx, expected=exp)

        spk, amt, tx = make_p2wsh_spend(bytes([OP_0, OP_IF]) + rp + bytes([OP_ENDIF, OP_1]), [])
        add("5_cscriptnum_limits", f"sw_unexec_if_push_{plen}b", spk, amt, tx, expected=exp)

    # Script size 10000 vs 10001
    for target_sz, exp in [(MAX_SCRIPT, True), (MAX_SCRIPT + 1, False)]:
        rem = target_sz - 4
        body = bytearray()
        while rem > 523:
            body += bytes([OP_PUSHDATA2]) + (500).to_bytes(2, "little") + (b"\xcc" * 500)
            rem -= 503
        dlen = rem - 3
        body += bytes([OP_PUSHDATA2]) + dlen.to_bytes(2, "little") + (b"\xcc" * dlen)
        ws_sz = bytes([OP_0, OP_IF]) + bytes(body) + bytes([OP_ENDIF, OP_1])
        require(len(ws_sz) == target_sz, "len(ws_sz) == target_sz")
        spk, amt, tx = make_p2wsh_spend(ws_sz, [])
        add("5_cscriptnum_limits", f"sw_script_size_{target_sz}", spk, amt, tx, expected=exp)

    # =========================================================================
    # Category 6: Control flow & disabled-opcode attacks
    # =========================================================================
    for dname, dop in DISABLED_OPCODES + [("OP_VERIF", OP_VERIF), ("OP_VERNOTIF", OP_VERNOTIF)]:
        ws_unexec = bytes([OP_0, OP_IF, dop, OP_ENDIF, OP_1])
        spk, amt, tx = make_p2wsh_spend(ws_unexec, [])
        add("6_control_flow", f"sw_unexec_{dname}_must_abort", spk, amt, tx, expected=False)

    # Opcodes allowed in unexecuted branches that abort when executed
    for rname, rop in [
        ("OP_RESERVED", OP_RESERVED),
        ("OP_VER", OP_VER),
        ("OP_RESERVED1", OP_RESERVED1),
        ("OP_RESERVED2", OP_RESERVED2),
        ("OP_RETURN", OP_RETURN),
    ]:
        spk_u, amt_u, tx_u = make_p2wsh_spend(bytes([OP_0, OP_IF, rop, OP_ENDIF, OP_1]), [])
        add("6_control_flow", f"sw_unexec_{rname}_allowed", spk_u, amt_u, tx_u, expected=True)
        spk_e, amt_e, tx_e = make_p2wsh_spend(bytes([OP_1, OP_IF, rop, OP_ENDIF, OP_1]), [])
        add("6_control_flow", f"sw_exec_{rname}_aborts", spk_e, amt_e, tx_e, expected=False)

    # Unbalanced IF / ELSE / ENDIF, multiple ELSE flipping, and unexecuted nOpCount 201 vs 202
    for cname, cws, cexp in [
        ("unclosed_if", bytes([OP_1, OP_IF, OP_1]), False),
        ("unclosed_unexec_if", bytes([OP_0, OP_IF, OP_1]), False),
        ("orphan_else", bytes([OP_1, OP_ELSE, OP_ENDIF]), False),
        ("orphan_endif", bytes([OP_1, OP_ENDIF]), False),
        ("double_else_flip", bytes([OP_1, OP_IF, OP_0, OP_ELSE, OP_0, OP_ELSE, OP_1, OP_ENDIF]), False),
        ("double_else_flip_true", bytes([OP_1, OP_IF, OP_1, OP_ELSE, OP_0, OP_ELSE, OP_DROP, OP_1, OP_ENDIF]), True),
        ("nested_unexec_if_else", bytes([OP_0, OP_IF, OP_IF, OP_ELSE, OP_ENDIF, OP_ENDIF, OP_1]), True),
        ("unexec_opcount_201_pass", bytes([OP_0, OP_IF] + [OP_NOP] * 199 + [OP_ENDIF, OP_1]), True),
        ("unexec_opcount_202_fail", bytes([OP_0, OP_IF] + [OP_NOP] * 200 + [OP_ENDIF, OP_1]), False),
    ]:
        spk, amt, tx = make_p2wsh_spend(cws, [])
        add("6_control_flow", f"sw_{cname}", spk, amt, tx, expected=cexp)

    # =========================================================================
    # Category 7: SegWit PQSB witness tampering on archived mainnet/pins-88-1
    # =========================================================================
    with open(os.path.join(MAINNET_DIR, "pins-88-1-funding.hex")) as f:
        ftx88 = parse_tx(bytes.fromhex(f.read().strip()))
    with open(os.path.join(MAINNET_DIR, "pins-88-1-spend.hex")) as f:
        shex88 = f.read().strip()
    stx88_base = parse_tx(bytes.fromhex(shex88))
    amt88, spk88 = ftx88.outputs[stx88_base.inputs[0].vout]
    require(len(stx88_base.inputs[0].witness) == 51, "len(stx88_base.inputs[0].witness) == 51")  # 1 + 5*9 + 4 + 1

    pos88 = {}
    cur = 1
    for i in range(8, -1, -1):
        d = {}
        if i < 4:
            d["tag"] = cur
            cur += 1
        for k in ("T", "A", "H", "B", "idx"):
            d[k] = cur
            cur += 1
        pos88[i] = d
    require(cur == 50, "cur == 50")

    def clone88():
        return parse_tx(bytes.fromhex(shex88))

    # Baseline valid spend
    add("7_pins88_tamper", "valid_baseline", spk88, amt88, clone88(), expected=True)

    # Duplicate pool index
    t = clone88()
    t.inputs[0].witness[pos88[1]["idx"]] = t.inputs[0].witness[pos88[0]["idx"]]
    add("7_pins88_tamper", "duplicate_pool_idx", spk88, amt88, t, expected=False)

    # Swap two pinned positions (0 and 1 -> breaks pin & gate digests) and two unpinned positions (5 and 6)
    for a, b, lbl in [(0, 1, "swap_pinned_0_1"), (5, 6, "swap_unpinned_5_6")]:
        t = clone88()
        for k in ("T", "A", "H", "B", "idx"):
            ia, ib = pos88[a][k], pos88[b][k]
            t.inputs[0].witness[ia], t.inputs[0].witness[ib] = t.inputs[0].witness[ib], t.inputs[0].witness[ia]
        add("7_pins88_tamper", lbl, spk88, amt88, t, expected=False)

    # Negative index (-1 = 0x81) & out-of-bounds index (79)
    t = clone88()
    t.inputs[0].witness[pos88[0]["idx"]] = b"\x81"
    add("7_pins88_tamper", "negative_idx0", spk88, amt88, t, expected=False)

    t = clone88()
    t.inputs[0].witness[pos88[0]["idx"]] = encode_num(79)
    add("7_pins88_tamper", "oob_idx0_79", spk88, amt88, t, expected=False)

    # Non-minimal 2-byte, 3-byte, 4-byte indices (consensus VALID!) vs 5-byte index (consensus INVALID!)
    for blen, exp in [(2, True), (3, True), (4, True), (5, False)]:
        t = clone88()
        raw_i = t.inputs[0].witness[pos88[0]["idx"]] or b"\x00"
        t.inputs[0].witness[pos88[0]["idx"]] = raw_i + b"\x00" * (blen - len(raw_i))
        add("7_pins88_tamper", f"nonminimal_{blen}b_idx0", spk88, amt88, t, expected=exp)

    # Truncate T_0 (breaks OP_SIZE == 55), pad T_0, missing witness item, extra witness item (CLEANSTACK)
    t = clone88()
    t.inputs[0].witness[pos88[0]["T"]] = t.inputs[0].witness[pos88[0]["T"]][:-1]
    add("7_pins88_tamper", "truncate_T0", spk88, amt88, t, expected=False)

    t = clone88()
    t.inputs[0].witness[pos88[0]["T"]] = t.inputs[0].witness[pos88[0]["T"]] + b"\x00"
    add("7_pins88_tamper", "pad_T0_extra_byte", spk88, amt88, t, expected=False)

    t = clone88()
    t.inputs[0].witness.insert(0, b"")
    add("7_pins88_tamper", "extra_witness_item_cleanstack", spk88, amt88, t, expected=False)

    t = clone88()
    t.inputs[0].witness.pop(0)
    add("7_pins88_tamper", "missing_witness_item", spk88, amt88, t, expected=False)

    # Bit flips in T_i, H_i, tag_i, and sig_ord
    for fld, p_idx in [("T", 0), ("T", 8), ("H", 0), ("H", 4), ("tag", 0), ("tag", 3)]:
        t = clone88()
        wi = pos88[p_idx][fld]
        ba = bytearray(t.inputs[0].witness[wi])
        ba[len(ba) // 2] ^= 0x01
        t.inputs[0].witness[wi] = bytes(ba)
        add("7_pins88_tamper", f"bitflip_{fld}_{p_idx}", spk88, amt88, t, expected=False)

    t = clone88()
    ba_ord = bytearray(t.inputs[0].witness[0])
    ba_ord[len(ba_ord) // 2] ^= 0x01
    t.inputs[0].witness[0] = bytes(ba_ord)
    add("7_pins88_tamper", "bitflip_sig_ord", spk88, amt88, t, expected=False)

    # Type-confusion attacks: substitute 20B hash or 0x30 DER sig as gate pubkeys A_0 / B_0
    for sub_lbl, sub_val in [("20b_hash", b"\x42" * 20), ("0x30_der_sig", stx88_base.inputs[0].witness[0])]:
        for kfld in ("A", "B"):
            t = clone88()
            t.inputs[0].witness[pos88[0][kfld]] = sub_val
            add("7_pins88_tamper", f"type_confuse_{kfld}0_with_{sub_lbl}", spk88, amt88, t, expected=False)

    # Hybrid 0x06/0x07 conversion of A_0, B_0, and ALL 18 gate keys (valid parity -> True, wrong parity -> False)
    for kfld in ("A", "B"):
        pt_k = ecc.decompress(stx88_base.inputs[0].witness[pos88[0][kfld]])
        require(pt_k is not None, "pt_k is not None")
        ok_pfx = 0x07 if (pt_k[1] & 1) else 0x06
        bad_pfx = 0x06 if (pt_k[1] & 1) else 0x07
        t_ok = clone88()
        t_ok.inputs[0].witness[pos88[0][kfld]] = bytes([ok_pfx]) + pt_k[0].to_bytes(32, "big") + pt_k[1].to_bytes(32, "big")
        add("7_pins88_tamper", f"hybrid_{kfld}0_valid_parity", spk88, amt88, t_ok, expected=True)

        t_bad = clone88()
        t_bad.inputs[0].witness[pos88[0][kfld]] = bytes([bad_pfx]) + pt_k[0].to_bytes(32, "big") + pt_k[1].to_bytes(32, "big")
        add("7_pins88_tamper", f"hybrid_{kfld}0_wrong_parity", spk88, amt88, t_bad, expected=False)

    t_all_hyb = clone88()
    for i in range(9):
        for kfld in ("A", "B"):
            wi = pos88[i][kfld]
            pt_k = ecc.decompress(t_all_hyb.inputs[0].witness[wi])
            pfx = 0x07 if (pt_k[1] & 1) else 0x06
            t_all_hyb.inputs[0].witness[wi] = bytes([pfx]) + pt_k[0].to_bytes(32, "big") + pt_k[1].to_bytes(32, "big")
    add("7_pins88_tamper", "hybrid_all_18_gate_keys_valid", spk88, amt88, t_all_hyb, expected=True)

    # =========================================================================
    # Category 8: Bare-Legacy non-push-only scriptSig & BIP 141/144/P2SH regressions
    # =========================================================================
    # OP_1 OP_DUP in scriptSig
    _, amt, tx = make_legacy_spend(bytes([OP_EQUAL]), bytes([OP_1, OP_DUP]))
    add("8_legacy_and_wrappers", "leg_scriptsig_op1_opdup", bytes([OP_EQUAL]), amt, tx, expected=True)

    # OP_1 OP_2 OP_ADD in scriptSig -> 3 == 3 in scriptPubKey
    _, amt, tx = make_legacy_spend(bytes([OP_3, OP_EQUAL]), bytes([OP_1, OP_2, OP_ADD]))
    add("8_legacy_and_wrappers", "leg_scriptsig_opadd", bytes([OP_3, OP_EQUAL]), amt, tx, expected=True)

    # OP_CODESEPARATOR in scriptSig resets pbegincodehash to 0 before scriptPubKey
    spk_cs_rst = bytes([OP_1, OP_DROP]) + push(pub_comp_even) + bytes([OP_CHECKSIG])
    _, amt, tx = make_legacy_spend(spk_cs_rst, b"")
    sig_rst = ecc.der(*ecc.sign(sk_even, full_legacy_digest(tx, 0, spk_cs_rst, 0x01)), 0x01)
    tx.inputs[0].script_sig = bytes([OP_1, OP_DROP, OP_CODESEPARATOR]) + push(sig_rst)
    add("8_legacy_and_wrappers", "leg_scriptsig_codesep_resets", spk_cs_rst, amt, tx, expected=True)

    # altStack resets between scriptSig and scriptPubKey (OP_FROMALTSTACK in scriptPubKey must fail!)
    _, amt, tx = make_legacy_spend(bytes([OP_FROMALTSTACK]), bytes([OP_1, OP_TOALTSTACK]))
    add("8_legacy_and_wrappers", "leg_altstack_does_not_leak_to_spk", bytes([OP_FROMALTSTACK]), amt, tx, expected=False)

    # nOpCount resets to 0 between scriptSig and scriptPubKey (150 + 150 = valid; 202 in scriptSig = invalid)
    _, amt, tx = make_legacy_spend(bytes([OP_NOP] * 150), bytes([OP_1] + [OP_NOP] * 150))
    add("8_legacy_and_wrappers", "leg_opcount_150_plus_150_resets", bytes([OP_NOP] * 150), amt, tx, expected=True)
    _, amt, tx = make_legacy_spend(bytes([OP_1]), bytes([OP_NOP] * 202))
    add("8_legacy_and_wrappers", "leg_scriptsig_202_ops_fails", bytes([OP_1]), amt, tx, expected=False)

    # Locked regression vectors from ScriptConformance wrapper findings (Items 2-6 + witness CastToBool):
    # (2a) Bare Legacy & non-witness P2SH with unexpected witness -> False
    _, amt, tx = make_legacy_spend(bytes([OP_1]), b"")
    tx.inputs[0].witness = [b"\x01"]
    add("8_legacy_and_wrappers", "reg_2a_bare_legacy_unexpected_witness", bytes([OP_1]), amt, tx, expected=False)

    redeem_1 = bytes([OP_1])
    spk_p2sh_1 = b"\xa9\x14" + hashlib.new("ripemd160", hashlib.sha256(redeem_1).digest()).digest() + b"\x87"
    _, amt, tx = make_legacy_spend(spk_p2sh_1, push(redeem_1))
    tx.inputs[0].witness = [b"\x01"]
    add("8_legacy_and_wrappers", "reg_2a_p2sh_unexpected_witness", spk_p2sh_1, amt, tx, expected=False)

    # (3) BIP 141 witness programs beyond P2WSH: P2WPKH empty witness, P2WPKH valid spend, v0 bad len, v1 malleated ss
    spk_wpkh_dummy = b"\x00\x14" + (b"\x11" * 20)
    _, amt, tx = make_legacy_spend(spk_wpkh_dummy, b"")
    add("8_legacy_and_wrappers", "reg_3_p2wpkh_empty_witness", spk_wpkh_dummy, amt, tx, expected=False)

    pkh_even = hashlib.new("ripemd160", hashlib.sha256(pub_comp_even).digest()).digest()
    spk_wpkh_real = b"\x00\x14" + pkh_even
    p2wpkh_sc = b"\x76\xa9\x14" + pkh_even + b"\x88\xac"
    _, amt, tx = make_legacy_spend(spk_wpkh_real, b"")
    sig_wpkh = ecc.der(*ecc.sign(sk_even, full_bip143_digest(tx, 0, p2wpkh_sc, amt, 0x01)), 0x01)
    tx.inputs[0].witness = [sig_wpkh, pub_comp_even]
    add("8_legacy_and_wrappers", "reg_3_p2wpkh_valid_spend", spk_wpkh_real, amt, tx, expected=True)

    _, amt, tx = make_legacy_spend(b"\x00\x02\x01\x01", b"")
    add("8_legacy_and_wrappers", "reg_3_wit_v0_wrong_len", b"\x00\x02\x01\x01", amt, tx, expected=False)

    _, amt, tx = make_legacy_spend(b"\x51\x02\x01\x01", bytes([OP_0]))
    add("8_legacy_and_wrappers", "reg_3_wit_v1_malleated_scriptsig", b"\x51\x02\x01\x01", amt, tx, expected=False)

    _, amt, tx = make_legacy_spend(b"\x51\x02\x01\x01", b"")
    add("8_legacy_and_wrappers", "reg_3_wit_v1_valid_anyone_can_spend", b"\x51\x02\x01\x01", amt, tx, expected=True)

    # All-zero / negative-zero witness program fails outer EvalScript CastToBool(stack.back()) before VerifyWitnessProgram
    for zname, zprog in [("bare_v1_0000", b"\x51\x02\x00\x00"), ("bare_v1_0080_negzero", b"\x51\x02\x00\x80")]:
        _, amt, tx = make_legacy_spend(zprog, b"")
        add("8_legacy_and_wrappers", f"reg_3_{zname}_eval_false", zprog, amt, tx, expected=False)

    spk_p2sh_v1_0000 = (
        b"\xa9\x14" + hashlib.new("ripemd160", hashlib.sha256(b"\x51\x02\x00\x00").digest()).digest() + b"\x87"
    )
    _, amt, tx = make_legacy_spend(spk_p2sh_v1_0000, push(b"\x51\x02\x00\x00"))
    add("8_legacy_and_wrappers", "reg_3_p2sh_v1_0000_eval_false", spk_p2sh_v1_0000, amt, tx, expected=False)

    # (4) P2SH-P2WSH WITNESS_MALLEATED_P2SH (extra push & non-minimal PUSHDATA1 push) + valid P2SH-P2WSH
    redeem_wsh = b"\x00\x20" + hashlib.sha256(redeem_1).digest()
    spk_sh_wsh = b"\xa9\x14" + hashlib.new("ripemd160", hashlib.sha256(redeem_wsh).digest()).digest() + b"\x87"
    _, amt, tx = make_legacy_spend(spk_sh_wsh, push(redeem_wsh))
    tx.inputs[0].witness = [redeem_1]
    add("8_legacy_and_wrappers", "reg_4_p2sh_p2wsh_valid", spk_sh_wsh, amt, tx, expected=True)

    _, amt, tx = make_legacy_spend(spk_sh_wsh, bytes([OP_1]) + push(redeem_wsh))
    tx.inputs[0].witness = [redeem_1]
    add("8_legacy_and_wrappers", "reg_4_p2sh_p2wsh_extra_push_fail", spk_sh_wsh, amt, tx, expected=False)

    _, amt, tx = make_legacy_spend(spk_sh_wsh, bytes([OP_PUSHDATA1, len(redeem_wsh)]) + redeem_wsh)
    tx.inputs[0].witness = [redeem_1]
    add("8_legacy_and_wrappers", "reg_4_p2sh_p2wsh_nonminimal_push_fail", spk_sh_wsh, amt, tx, expected=False)

    # (5) P2SH with OP_PUSHDATA4 in scriptSig -> True
    _, amt, tx = make_legacy_spend(spk_p2sh_1, bytes([OP_PUSHDATA4, 0x01, 0x00, 0x00, 0x00, OP_1]))
    add("8_legacy_and_wrappers", "reg_5_p2sh_pushdata4_pass", spk_p2sh_1, amt, tx, expected=True)

    # (6) BIP 144 superfluous witness marker (0x00 0x01 with 0 witness items) & bad witness flag 0x00 0x02 -> False ('0')
    raw_superfluous = (
        struct.pack("<i", 2)
        + b"\x00\x01"
        + b"\x01"
        + (b"\x11" * 32)
        + struct.pack("<I", 0)
        + b"\x00"
        + struct.pack("<I", 0xFFFFFFFF)
        + b"\x01"
        + struct.pack("<q", 1000)
        + b"\x01\x51"
        + b"\x00"
        + struct.pack("<I", 0)
    )
    add_raw(
        "8_legacy_and_wrappers", "reg_6_superfluous_witness_marker", bytes([OP_1]), 1000, raw_superfluous, expected=False
    )

    raw_bad_flag = (
        struct.pack("<i", 2)
        + b"\x00\x02"
        + b"\x01"
        + (b"\x11" * 32)
        + struct.pack("<I", 0)
        + b"\x00"
        + struct.pack("<I", 0xFFFFFFFF)
        + b"\x01"
        + struct.pack("<q", 1000)
        + b"\x01\x51"
        + b"\x01\x01\x51"
        + struct.pack("<I", 0)
    )
    add_raw("8_legacy_and_wrappers", "reg_6_bad_witness_flag_0x02", bytes([OP_1]), 1000, raw_bad_flag, expected=False)

    # =========================================================================
    # Category 9: Deterministic seeded randomized fuzzer (260 generated cases)
    # =========================================================================
    key_pool = [
        (sk_even, pub_comp_even),
        (sk_even, pub_uncomp_even),
        (sk_even, pub_hyb06_even_ok),
        (sk_even, pub_hyb07_even_bad),
        (sk_odd, pub_comp_odd),
        (sk_odd, pub_uncomp_odd),
        (sk_odd, pub_hyb07_odd_ok),
        (sk_odd, pub_hyb06_odd_bad),
        (sk_two, ecc.compress(pt_two)),
        (sk_even, b"\x11" * 20),
        (sk_even, b"\x30" + b"\x22" * 32),
        (sk_even, b"\x02" + ecc.P.to_bytes(32, "big")),
        (sk_even, b""),
    ]
    vm_ops = [
        OP_1NEGATE, OP_1, OP_2, OP_3, OP_NOP, OP_VERIFY, OP_TOALTSTACK, OP_FROMALTSTACK,
        OP_2DROP, OP_2DUP, OP_3DUP, OP_2OVER, OP_2ROT, OP_2SWAP, OP_IFDUP, OP_DEPTH,
        OP_DROP, OP_DUP, OP_NIP, OP_OVER, OP_PICK, OP_ROLL, OP_ROT, OP_SWAP, OP_TUCK,
        OP_SIZE, OP_EQUAL, OP_EQUALVERIFY, OP_1ADD, OP_1SUB, OP_NEGATE, OP_ABS, OP_NOT,
        OP_0NOTEQUAL, OP_ADD, OP_SUB, OP_BOOLAND, OP_BOOLOR, OP_NUMEQUAL, OP_NUMEQUALVERIFY,
        OP_NUMNOTEQUAL, OP_LESSTHAN, OP_GREATERTHAN, OP_LESSTHANOREQUAL, OP_GREATERTHANOREQUAL,
        OP_MIN, OP_MAX, OP_WITHIN, OP_RIPEMD160, OP_SHA1, OP_SHA256, OP_HASH160, OP_HASH256,
        OP_CODESEPARATOR, OP_NOP1, OP_NOP4, OP_NOP10,
    ]
    hazard_ops = [
        OP_RESERVED, OP_VER, OP_VERIF, OP_VERNOTIF, OP_RETURN, OP_CAT, OP_INVERT, OP_2MUL, OP_MUL, 0xBA, 0xFF
    ]
    data_pool = [
        b"", b"\x00", b"\x80", b"\x00\x00", b"\x00\x80", b"\x01\x00", b"\x00\x00\x00\x80",
        b"\x00\x00\x00\x00\x80", b"\x01\x00\x00\x00\x00", b"\x00\x00\x00\x80\x00",
        b"\xff\xff\xff\x7f", b"\xff\xff\xff\xff", b"\x01", b"\x81", b"\xab" * 4, b"\x55" * 33, b"\xee" * 520,
    ]

    # 130 randomized VM programs (SegWit v0 & Bare Legacy)
    for i in range(130):
        init_items = [rng.choice(data_pool) for _ in range(rng.randint(0, 7))]
        scr = bytearray()
        depth_if = 0
        for _ in range(rng.randint(2, 22)):
            r_draw = rng.random()
            if r_draw < 0.35:
                d = rng.choice(data_pool)
                enc_mode = rng.randint(0, 3)
                if enc_mode == 0 or len(d) > 255:
                    scr += push(d)
                elif enc_mode == 1:
                    scr += bytes([OP_PUSHDATA1, len(d)]) + d
                elif enc_mode == 2:
                    scr += bytes([OP_PUSHDATA2]) + len(d).to_bytes(2, "little") + d
                else:
                    scr += bytes([OP_PUSHDATA4]) + len(d).to_bytes(4, "little") + d
            elif r_draw < 0.50:
                if depth_if < 4 and rng.random() < 0.6:
                    scr.append(rng.choice([OP_IF, OP_NOTIF]))
                    depth_if += 1
                elif depth_if > 0 and rng.random() < 0.45:
                    scr.append(OP_ELSE)
                elif depth_if > 0:
                    scr.append(OP_ENDIF)
                    depth_if -= 1
            elif r_draw < 0.56:
                scr.append(rng.choice(hazard_ops))
            else:
                scr.append(rng.choice(vm_ops))
        if rng.random() < 0.88:
            while depth_if > 0:
                scr.append(OP_ENDIF)
                depth_if -= 1
        # Avoid accidentally forming a bare witness program (4..42B starting OP_0/OP_1..OP_16 + matching len)
        if i % 2 == 0:
            spk, amt, tx = make_p2wsh_spend(bytes(scr), init_items)
            add("9_seeded_fuzzer", f"rand_vm_sw_{i}", spk, amt, tx)
        else:
            spk_leg = bytes([OP_NOP]) + bytes(scr)
            ss_leg = b"".join(push(x) for x in init_items)
            _, amt, tx = make_legacy_spend(spk_leg, ss_leg)
            add("9_seeded_fuzzer", f"rand_vm_leg_{i}", spk_leg, amt, tx)

    # 130 randomized ECDSA / multisig / FindAndDelete / sighash / DER programs
    for i in range(130):
        is_sw = (i % 2 == 0)
        n_in = rng.randint(1, 3)
        n_out = rng.randint(1, 3)
        in_idx = rng.randrange(n_in)
        amt = rng.choice([0, 1, 546, 100_000, (1 << 48) + 99])
        ht = rng.choice(corner_hts + [rng.randrange(256)])
        negate = rng.random() < 0.5

        if rng.random() < 0.55:
            sk_u, pk_u = rng.choice(key_pool)
            pre_sep = bytes([OP_CODESEPARATOR]) if rng.random() < 0.45 else b""
            post_sep = bytes([OP_CODESEPARATOR]) if rng.random() < 0.45 else b""
            tail = (bytes([OP_CHECKSIG]) + post_sep + bytes([OP_NOT])) if negate else (
                bytes([OP_CHECKSIGVERIFY]) + post_sep + bytes([OP_1])
            )
            base_tail = push(pk_u) + tail
            ws = pre_sep + base_tail
            if is_sw:
                spk, _, tx = make_p2wsh_spend(ws, [b""], amount=amt, n_inputs=n_in, n_outputs=n_out, input_index=in_idx)
                z = full_bip143_digest(tx, in_idx, base_tail, amt, ht)
            else:
                _, _, tx = make_legacy_spend(ws, b"", amount=amt, n_inputs=n_in, n_outputs=n_out, input_index=in_idx)
                z = full_legacy_digest(tx, in_idx, strip_separators(base_tail), ht)
                spk = ws

            r, s = ecc.sign(sk_u, z)
            mode = rng.randrange(9)
            if mode == 0:
                sig = ecc.der(r, s, ht)
            elif mode == 1:
                sig = ecc.der(r, ecc.N - s, ht)
            elif mode == 2:
                sig = b""
            elif mode == 3:
                sig = ecc.der(r, s ^ 1, ht)
            elif mode == 4:
                sig = b"\x30\x06\x02\x01\x00\x02\x01\x01" + bytes([ht])
            elif mode == 5:
                sig = ecc.der(ecc.N, s, ht)
            elif mode == 6:
                sig = ecc.der(1 << 264, s, ht)
            elif mode == 7:
                sig = b"\x30\x07\x02\x02\x00\x01\x02\x01\x01" + bytes([ht])
            else:
                sig = ecc.der(r, s, ht) + b"\x00"

            if is_sw:
                tx.inputs[in_idx].witness[0] = sig
            else:
                if rng.random() < 0.4 and len(sig) <= 75:
                    spk = pre_sep + push(sig) + bytes([OP_DROP]) + base_tail
                tx.inputs[in_idx].script_sig = push(sig)
            add("9_seeded_fuzzer", f"rand_sig_{'sw' if is_sw else 'leg'}_{i}", spk, amt, tx, idx=in_idx)
        else:
            nk = rng.randint(0, 5)
            ns = rng.randint(0, nk)
            chosen = [rng.choice(key_pool[:8]) for _ in range(nk)]
            dummy = rng.choice([b"", b"", b"", b"\x00", b"\x80"])
            tail = bytes([OP_CHECKMULTISIG, OP_NOT]) if negate else bytes([OP_CHECKMULTISIGVERIFY, OP_1])
            ws = b"".join(push(pk) for _, pk in chosen) + num(nk) + tail
            if is_sw:
                spk, _, tx = make_p2wsh_spend(
                    ws, [dummy] + [b""] * ns + [encode_num(ns)], amount=amt, n_inputs=n_in, n_outputs=n_out, input_index=in_idx
                )
                z = full_bip143_digest(tx, in_idx, ws, amt, ht)
            else:
                _, _, tx = make_legacy_spend(ws, b"", amount=amt, n_inputs=n_in, n_outputs=n_out, input_index=in_idx)
                z = full_legacy_digest(tx, in_idx, strip_separators(ws), ht)
                spk = ws

            idxs = sorted(rng.sample(range(nk), ns))
            if len(idxs) >= 2 and rng.random() < 0.25:
                idxs.reverse()
            sigs = []
            for ki in idxs:
                ri, si = ecc.sign(chosen[ki][0], z)
                if rng.random() < 0.35:
                    si = ecc.N - si
                sigs.append(ecc.der(ri, si, ht))
            if sigs and rng.random() < 0.25:
                sigs[rng.randrange(len(sigs))] = rng.choice([b"", non_strict_probe])

            if is_sw:
                tx.inputs[in_idx].witness = [dummy] + sigs + [encode_num(ns), ws]
            else:
                tx.inputs[in_idx].script_sig = push(dummy) + b"".join(push(s) for s in sigs) + num(ns)
            add("9_seeded_fuzzer", f"rand_msig_{'sw' if is_sw else 'leg'}_{i}", spk, amt, tx, idx=in_idx)

    # -----------------------------------------------------------------------
    # 10. Deterministic per-opcode, wrapper & int64-amount boundary killers
    # -----------------------------------------------------------------------
    def add_vm_both(name, ws, want):
        spk_sw, amt_sw, tx_sw = make_p2wsh_spend(ws, [])
        add("10_opcode_boundaries", f"sw/{name}", spk_sw, amt_sw, tx_sw, expected=want)
        spk_lg, amt_lg, tx_lg = make_legacy_spend(ws, b"")
        add("10_opcode_boundaries", f"leg/{name}", spk_lg, amt_lg, tx_lg, expected=want)

    # Arithmetic, comparison, and boolean opcodes (exact accept/reject boundaries)
    add_vm_both("within_lo_eq", num(5) + num(5) + num(10) + bytes([OP_WITHIN]), True)
    add_vm_both("within_lo_lt", num(4) + num(5) + num(10) + bytes([OP_WITHIN]), False)
    add_vm_both("within_hi_lt", num(9) + num(5) + num(10) + bytes([OP_WITHIN]), True)
    add_vm_both("within_hi_eq", num(10) + num(5) + num(10) + bytes([OP_WITHIN]), False)
    add_vm_both("within_hi_gt", num(11) + num(5) + num(10) + bytes([OP_WITHIN]), False)

    add_vm_both("lte_eq", num(3) + num(3) + bytes([OP_LESSTHANOREQUAL]), True)
    add_vm_both("lte_lt", num(2) + num(3) + bytes([OP_LESSTHANOREQUAL]), True)
    add_vm_both("lte_gt", num(4) + num(3) + bytes([OP_LESSTHANOREQUAL]), False)

    add_vm_both("lt_lt", num(2) + num(3) + bytes([OP_LESSTHAN]), True)
    add_vm_both("lt_eq", num(3) + num(3) + bytes([OP_LESSTHAN]), False)
    add_vm_both("lt_gt", num(4) + num(3) + bytes([OP_LESSTHAN]), False)

    add_vm_both("gt_gt", num(4) + num(3) + bytes([OP_GREATERTHAN]), True)
    add_vm_both("gt_eq", num(3) + num(3) + bytes([OP_GREATERTHAN]), False)
    add_vm_both("gt_lt", num(2) + num(3) + bytes([OP_GREATERTHAN]), False)

    add_vm_both("gte_eq", num(3) + num(3) + bytes([OP_GREATERTHANOREQUAL]), True)
    add_vm_both("gte_gt", num(4) + num(3) + bytes([OP_GREATERTHANOREQUAL]), True)
    add_vm_both("gte_lt", num(2) + num(3) + bytes([OP_GREATERTHANOREQUAL]), False)

    add_vm_both("max_2_5", num(2) + num(5) + bytes([OP_MAX]) + num(5) + bytes([OP_EQUAL]), True)
    add_vm_both("max_5_2", num(5) + num(2) + bytes([OP_MAX]) + num(5) + bytes([OP_EQUAL]), True)
    add_vm_both("min_2_5", num(2) + num(5) + bytes([OP_MIN]) + num(2) + bytes([OP_EQUAL]), True)
    add_vm_both("min_5_2", num(5) + num(2) + bytes([OP_MIN]) + num(2) + bytes([OP_EQUAL]), True)

    add_vm_both("sub_5_2", num(5) + num(2) + bytes([OP_SUB]) + num(3) + bytes([OP_EQUAL]), True)
    add_vm_both("1sub_5", num(5) + bytes([OP_1SUB]) + num(4) + bytes([OP_EQUAL]), True)
    add_vm_both("1add_5", num(5) + bytes([OP_1ADD]) + num(6) + bytes([OP_EQUAL]), True)
    add_vm_both("1negate_val", bytes([OP_1NEGATE]) + push(b"\x81") + bytes([OP_EQUAL]), True)
    add_vm_both("negate_3", num(3) + bytes([OP_NEGATE]) + push(encode_num(-3)) + bytes([OP_EQUAL]), True)
    add_vm_both("negate_m3", push(encode_num(-3)) + bytes([OP_NEGATE]) + num(3) + bytes([OP_EQUAL]), True)
    add_vm_both("abs_m3", push(encode_num(-3)) + bytes([OP_ABS]) + num(3) + bytes([OP_EQUAL]), True)
    add_vm_both("abs_3", num(3) + bytes([OP_ABS]) + num(3) + bytes([OP_EQUAL]), True)

    add_vm_both("0notequal_0", bytes([OP_0, OP_0NOTEQUAL]), False)
    add_vm_both("0notequal_2", num(2) + bytes([OP_0NOTEQUAL, OP_1, OP_EQUAL]), True)
    add_vm_both("booland_10", bytes([OP_1, OP_0, OP_BOOLAND]), False)
    add_vm_both("booland_01", bytes([OP_0, OP_1, OP_BOOLAND]), False)
    add_vm_both("booland_11", bytes([OP_1, OP_1, OP_BOOLAND]), True)
    add_vm_both("boolor_10", bytes([OP_1, OP_0, OP_BOOLOR]), True)
    add_vm_both("boolor_01", bytes([OP_0, OP_1, OP_BOOLOR]), True)
    add_vm_both("boolor_00", bytes([OP_0, OP_0, OP_BOOLOR]), False)
    add_vm_both("numnotequal_12", bytes([OP_1, OP_2, OP_NUMNOTEQUAL]), True)
    add_vm_both("numnotequal_22", bytes([OP_2, OP_2, OP_NUMNOTEQUAL]), False)
    add_vm_both("numequal_22", bytes([OP_2, OP_2, OP_NUMEQUAL]), True)
    add_vm_both("numequal_23", bytes([OP_2, OP_3, OP_NUMEQUAL]), False)

    # Stack manipulation, altstack, and upgradable NOP opcodes
    add_vm_both("fromaltstack_pops", bytes([OP_1, OP_TOALTSTACK, OP_FROMALTSTACK, OP_FROMALTSTACK]), False)
    add_vm_both("swap_exact", bytes([OP_1, OP_2, OP_SWAP, OP_1, OP_EQUALVERIFY, OP_2, OP_EQUAL]), True)
    add_vm_both(
        "3dup_exact",
        bytes([
            OP_1, OP_2, OP_3, OP_3DUP,
            OP_3, OP_EQUALVERIFY, OP_2, OP_EQUALVERIFY, OP_1, OP_EQUALVERIFY,
            OP_3, OP_EQUALVERIFY, OP_2, OP_EQUALVERIFY, OP_1, OP_EQUAL,
        ]),
        True,
    )
    add_vm_both("nop1_ok", bytes([OP_NOP1, OP_1]), True)
    add_vm_both("nop4_ok", bytes([OP_NOP4, OP_1]), True)
    add_vm_both("nop10_ok", bytes([OP_NOP10, OP_1]), True)
    add_vm_both("checkmultisig_neg_ns_aborts", bytes([OP_0, OP_1NEGATE]) + push(pub_comp_even) + bytes([OP_1, OP_CHECKMULTISIG]), False)
    add_vm_both("checkmultisig_neg_ns_not_aborts", bytes([OP_0, OP_1NEGATE]) + push(pub_comp_even) + bytes([OP_1, OP_CHECKMULTISIG, OP_NOT]), False)
    add_vm_both(
        "verify_pops_top",
        bytes([OP_2, OP_1, OP_VERIFY, OP_DEPTH, OP_1, OP_EQUALVERIFY, OP_2, OP_EQUAL]),
        True,
    )
    add_vm_both("verify_fails_0", bytes([OP_0, OP_VERIFY, OP_1]), False)
    add_vm_both(
        "nip_exact",
        bytes([OP_1, OP_2, OP_NIP, OP_DEPTH, OP_1, OP_EQUALVERIFY, OP_2, OP_EQUAL]),
        True,
    )
    add_vm_both(
        "rot_exact",
        bytes([OP_1, OP_2, OP_3, OP_ROT, OP_1, OP_EQUALVERIFY, OP_3, OP_EQUALVERIFY, OP_2, OP_EQUAL]),
        True,
    )
    add_vm_both(
        "tuck_exact",
        bytes([OP_1, OP_2, OP_TUCK, OP_2, OP_EQUALVERIFY, OP_1, OP_EQUALVERIFY, OP_2, OP_EQUAL]),
        True,
    )
    add_vm_both(
        "2swap_exact",
        bytes([OP_1, OP_2, OP_3, OP_4, OP_2SWAP, OP_2, OP_EQUALVERIFY, OP_1, OP_EQUALVERIFY, OP_4, OP_EQUALVERIFY, OP_3, OP_EQUAL]),
        True,
    )
    add_vm_both(
        "2over_exact",
        bytes([
            OP_1, OP_2, OP_3, OP_4, OP_2OVER,
            OP_2, OP_EQUALVERIFY, OP_1, OP_EQUALVERIFY,
            OP_4, OP_EQUALVERIFY, OP_3, OP_EQUALVERIFY,
            OP_2, OP_EQUALVERIFY, OP_1, OP_EQUAL,
        ]),
        True,
    )
    add_vm_both(
        "2rot_exact",
        bytes([
            OP_1, OP_2, OP_3, OP_4, num(5)[0], num(6)[0], OP_2ROT,
            OP_2, OP_EQUALVERIFY, OP_1, OP_EQUALVERIFY,
            num(6)[0], OP_EQUALVERIFY, num(5)[0], OP_EQUALVERIFY,
            OP_4, OP_EQUALVERIFY, OP_3, OP_EQUAL,
        ]),
        True,
    )
    add_vm_both(
        "ifdup_truthy",
        bytes([OP_2, OP_IFDUP, OP_DEPTH, OP_2, OP_EQUALVERIFY, OP_2, OP_EQUALVERIFY, OP_2, OP_EQUAL]),
        True,
    )
    add_vm_both(
        "ifdup_falsy",
        bytes([OP_0, OP_IFDUP, OP_DEPTH, OP_1, OP_EQUALVERIFY, OP_0, OP_EQUAL]),
        True,
    )

    # HASH256 exact double-SHA256 check (kills single-SHA256)
    add_vm_both("hash256_abc", push(b"abc") + bytes([OP_HASH256]) + push(sha256d(b"abc")) + bytes([OP_EQUAL]), True)

    # OP_CHECKMULTISIG (non-verify) with ns > nk + OP_NOT must ABORT (False), not push false!
    ws_ns_gt_nk = bytes([OP_0, OP_0, OP_0, OP_2]) + push(pub_comp_even) + bytes([OP_1, OP_CHECKMULTISIG, OP_NOT])
    add_vm_both("checkmultisig_ns_gt_nk_aborts", ws_ns_gt_nk, False)

    # Wrapper survivor killers:
    # (a) Non-canonical varint in tx (0xfd 01 00 for vin_count = 1) -> False
    raw_noncanon_varint = (
        struct.pack("<i", 1)
        + b"\xfd\x01\x00"  # non-canonical varint for 1
        + b"\x11" * 32
        + struct.pack("<I", 0)
        + b"\x00"
        + struct.pack("<I", 0xFFFFFFFF)
        + b"\x01"
        + struct.pack("<q", 1000)
        + b"\x01\x51"
        + struct.pack("<I", 0)
    )
    add_raw("10_opcode_boundaries", "wrap/noncanon_varint_tx", bytes([OP_1]), 100000, raw_noncanon_varint, 0, expected=False)

    # (b) P2WSH with WRONG witnessScript (sha256(witnessScript) != program) -> False
    spk_p2wsh_wrong = b"\x00\x20" + hashlib.sha256(bytes([OP_1])).digest()
    tx_p2wsh_wrong = Tx(version=2)
    tx_p2wsh_wrong.inputs.append(Input("11" * 32, 0, witness=[bytes([OP_2])]))
    tx_p2wsh_wrong.outputs.append((1000, bytes([OP_1])))
    add("10_opcode_boundaries", "wrap/p2wsh_wrong_witness_script", spk_p2wsh_wrong, 100000, tx_p2wsh_wrong, expected=False)

    # (c) 23-byte script starting 0xa9 and ending 0x87 WITHOUT 0x14 at byte 1 (NOT P2SH!)
    # Bare Legacy runs: push(0x00) OP_HASH160 OP_DROP <18B> OP_DUP OP_EQUAL -> True.
    # A buggy isP2SH omitting spk[1]==0x14 treats redeem=0x00 (OP_0) as P2SH -> False.
    spk_fake_p2sh = bytes([OP_HASH160, OP_DROP, 0x12]) + b"\x00" * 18 + bytes([OP_DUP, OP_EQUAL])
    require(
        len(spk_fake_p2sh) == 23 and spk_fake_p2sh[0] == 0xA9 and spk_fake_p2sh[1] != 0x14 and spk_fake_p2sh[22] == 0x87,
        "fake P2SH scriptPubKey shape",
    )
    _, amt_fp, tx_fp = make_legacy_spend(spk_fake_p2sh, push(b"\x00"))
    add("10_opcode_boundaries", "wrap/non_p2sh_23B_no_0x14", spk_fake_p2sh, amt_fp, tx_fp, expected=True)

    # (d) Witness program length boundaries: 3B & 43B are NOT witness programs (non-empty scriptSig accepted as Legacy),
    #     while 4B & 42B ARE witness programs (non-empty scriptSig rejected as malleated).
    spk_wp_3 = bytes([OP_1, 1, 1])
    _, amt_wp3, tx_wp3 = make_legacy_spend(spk_wp_3, bytes([OP_0]))
    add("10_opcode_boundaries", "wrap/witprog_len_3_is_legacy", spk_wp_3, amt_wp3, tx_wp3, expected=True)

    spk_wp_42 = bytes([OP_1, 40]) + b"\x01" * 40
    _, amt_wp42_ok, tx_wp42_ok = make_legacy_spend(spk_wp_42, b"")
    add("10_opcode_boundaries", "wrap/witprog_len_42_valid", spk_wp_42, amt_wp42_ok, tx_wp42_ok, expected=True)
    _, amt_wp42_bad, tx_wp42_bad = make_legacy_spend(spk_wp_42, bytes([OP_0]))
    add("10_opcode_boundaries", "wrap/witprog_len_42_malleated", spk_wp_42, amt_wp42_bad, tx_wp42_bad, expected=False)

    spk_wp_43 = bytes([OP_1, 41]) + b"\x01" * 41
    _, amt_wp43, tx_wp43 = make_legacy_spend(spk_wp_43, bytes([OP_0]))
    add("10_opcode_boundaries", "wrap/witprog_len_43_is_legacy", spk_wp_43, amt_wp43, tx_wp43, expected=True)

    # (e) Witness-v0 amount >= 2^63 (int64 < 0) boundary vs 2^63 - 1
    amt_max_i64 = (1 << 63) - 1
    amt_neg_i64 = 1 << 63
    ws_cs = push(pub_comp_even) + bytes([OP_CHECKSIG])
    ws_cs_not = push(pub_comp_even) + bytes([OP_CHECKSIG, OP_NOT])
    for amt_label, amt_val, expect_sw_cs, expect_sw_not in [
        ("max_i64", amt_max_i64, True, False),
        ("min_neg_i64", amt_neg_i64, False, True),
    ]:
        spk_s, _, tx_s = make_p2wsh_spend(ws_cs, [b""], amount=amt_val)
        z_s = full_bip143_digest(tx_s, 0, ws_cs, amt_val, 0x01)
        r_s, s_s = ecc.sign(sk_even, z_s)
        tx_s.inputs[0].witness[0] = ecc.der(r_s, s_s, 0x01)
        add("10_opcode_boundaries", f"amt/p2wsh_cs_{amt_label}", spk_s, amt_val, tx_s, expected=expect_sw_cs)

        spk_n, _, tx_n = make_p2wsh_spend(ws_cs_not, [b""], amount=amt_val)
        z_n = full_bip143_digest(tx_n, 0, ws_cs_not, amt_val, 0x01)
        r_n, s_n = ecc.sign(sk_even, z_n)
        tx_n.inputs[0].witness[0] = ecc.der(r_n, s_n, 0x01)
        add("10_opcode_boundaries", f"amt/p2wsh_cs_not_{amt_label}", spk_n, amt_val, tx_n, expected=expect_sw_not)

        # P2WPKH at 2^63-1 vs 2^63
        pkh = hashlib.new("ripemd160", hashlib.sha256(pub_comp_even).digest()).digest()
        spk_wpkh = b"\x00\x14" + pkh
        p2wpkh_code = b"\x76\xa9\x14" + pkh + b"\x88\xac"
        tx_wpkh = Tx(version=2)
        tx_wpkh.inputs.append(Input("11" * 32, 0, witness=[b"", pub_comp_even]))
        tx_wpkh.outputs.append((1000, bytes([OP_1])))
        z_w = full_bip143_digest(tx_wpkh, 0, p2wpkh_code, amt_val, 0x01)
        r_w, s_w = ecc.sign(sk_even, z_w)
        tx_wpkh.inputs[0].witness[0] = ecc.der(r_w, s_w, 0x01)
        add("10_opcode_boundaries", f"amt/p2wpkh_{amt_label}", spk_wpkh, amt_val, tx_wpkh, expected=expect_sw_cs)

        # Legacy is unaffected by amount >= 2^63
        spk_l, _, tx_l = make_legacy_spend(ws_cs, b"", amount=amt_val)
        z_l = full_legacy_digest(tx_l, 0, ws_cs, 0x01)
        r_l, s_l = ecc.sign(sk_even, z_l)
        tx_l.inputs[0].script_sig = push(ecc.der(r_l, s_l, 0x01))
        add("10_opcode_boundaries", f"amt/legacy_cs_{amt_label}", spk_l, amt_val, tx_l, expected=True)

        # P2SH-P2WSH at 2^63-1 vs 2^63
        redeem_wsh = b"\x00\x20" + hashlib.sha256(ws_cs).digest()
        spk_p2sh_wsh = b"\xa9\x14" + hashlib.new("ripemd160", hashlib.sha256(redeem_wsh).digest()).digest() + b"\x87"
        tx_pwsh = Tx(version=2)
        tx_pwsh.inputs.append(Input("11" * 32, 0, script_sig=push(redeem_wsh), witness=[b"", ws_cs]))
        tx_pwsh.outputs.append((1000, bytes([OP_1])))
        z_pwsh = full_bip143_digest(tx_pwsh, 0, ws_cs, amt_val, 0x01)
        r_pwsh, s_pwsh = ecc.sign(sk_even, z_pwsh)
        tx_pwsh.inputs[0].witness[0] = ecc.der(r_pwsh, s_pwsh, 0x01)
        add("10_opcode_boundaries", f"amt/p2sh_p2wsh_cs_{amt_label}", spk_p2sh_wsh, amt_val, tx_pwsh, expected=expect_sw_cs)

        # P2SH-P2WPKH at 2^63-1 vs 2^63
        redeem_wpkh = b"\x00\x14" + pkh
        spk_p2sh_wpkh = b"\xa9\x14" + hashlib.new("ripemd160", hashlib.sha256(redeem_wpkh).digest()).digest() + b"\x87"
        tx_pwpkh = Tx(version=2)
        tx_pwpkh.inputs.append(Input("11" * 32, 0, script_sig=push(redeem_wpkh), witness=[b"", pub_comp_even]))
        tx_pwpkh.outputs.append((1000, bytes([OP_1])))
        z_pwpkh = full_bip143_digest(tx_pwpkh, 0, p2wpkh_code, amt_val, 0x01)
        r_pwpkh, s_pwpkh = ecc.sign(sk_even, z_pwpkh)
        tx_pwpkh.inputs[0].witness[0] = ecc.der(r_pwpkh, s_pwpkh, 0x01)
        add("10_opcode_boundaries", f"amt/p2sh_p2wpkh_{amt_label}", spk_p2sh_wpkh, amt_val, tx_pwpkh, expected=expect_sw_cs)

    # Category 11: Legacy PQSB adversarial tampering on mainnet/legacy-124-1
    lock124, spk124, amt124, shex124, stack124, pos124, sol124 = _load_mainnet_legacy124()

    def make_tx124(items=None, raw_script_sig=None):
        t = parse_tx(bytes.fromhex(shex124))
        if raw_script_sig is not None:
            t.inputs[0].script_sig = raw_script_sig
        else:
            t.inputs[0].script_sig = b"".join(push(x) for x in items)
        return t

    add("11_legacy124_tamper", "valid_baseline", spk124, amt124, make_tx124(stack124), expected=True)
    add("11_legacy124_tamper", "depth_56_missing_bottom", spk124, amt124, make_tx124(stack124[1:]), expected=False)
    add("11_legacy124_tamper", "depth_56_missing_top_cosig", spk124, amt124, make_tx124(stack124[:-1]), expected=False)
    add("11_legacy124_tamper", "depth_58_extra_bottom", spk124, amt124, make_tx124([b""] + stack124), expected=False)
    add("11_legacy124_tamper", "depth_58_extra_top", spk124, amt124, make_tx124(stack124 + [b"\x01"]), expected=False)

    mi3_honest = decode_num(stack124[0])
    ss_1add_57 = push(encode_num(mi3_honest - 1)) + bytes([OP_1ADD]) + b"".join(push(x) for x in stack124[1:])
    add(
        "11_legacy124_tamper",
        "nonpushonly_57_items_1add_mi3_valid",
        spk124,
        amt124,
        make_tx124(raw_script_sig=ss_1add_57),
        expected=True,
    )
    ss_nop_57 = bytes([OP_NOP]) + b"".join(push(x) for x in stack124)
    add(
        "11_legacy124_tamper",
        "nonpushonly_57_items_nop_valid",
        spk124,
        amt124,
        make_tx124(raw_script_sig=ss_nop_57),
        expected=True,
    )
    ss_dup_57_bad = b"".join(push(x) for x in stack124[:-1]) + bytes([OP_DUP])
    add(
        "11_legacy124_tamper",
        "nonpushonly_57_items_dup_A0_as_cosig_fail",
        spk124,
        amt124,
        make_tx124(raw_script_sig=ss_dup_57_bad),
        expected=False,
    )

    for slot_i in range(4):
        mi_pos = pos124[("mi", slot_i)]
        honest_mi = decode_num(stack124[mi_pos])
        ci = lock124.consts[("c", slot_i)]

        st_neg = list(stack124)
        st_neg[mi_pos] = b"\x81"  # -1 passes <c_i> OP_MIN and fails OP_ROLL
        add("11_legacy124_tamper", f"scalar_mi{slot_i}_neg1", spk124, amt124, make_tx124(st_neg), expected=False)

        st_zero = list(stack124)
        st_zero[mi_pos] = b""  # 0 points to P_{0,0} (slot 0) or aux commitment C_1 (slots 1..3)
        add("11_legacy124_tamper", f"scalar_mi{slot_i}_zero", spk124, amt124, make_tx124(st_zero), expected=False)

        for lbl_off, cand_mi in [("eq_c", ci), ("c_plus_1", ci + 1), ("c_plus_100", ci + 100)]:
            if cand_mi == honest_mi:
                st_m1 = list(stack124)
                st_m1[mi_pos] = encode_num(ci - 1)
                add(
                    "11_legacy124_tamper",
                    f"scalar_mi{slot_i}_c_minus_1",
                    spk124,
                    amt124,
                    make_tx124(st_m1),
                    expected=False,
                )
                continue
            st_c = list(stack124)
            st_c[mi_pos] = encode_num(cand_mi)
            # When honest_mi == c_i (as in slot 3 where mi_3 == c_3 == 522), <c_i> OP_MIN clamps >c_i back to honest_mi.
            exp_clamp = min(cand_mi, ci) == honest_mi
            add(
                "11_legacy124_tamper",
                f"scalar_mi{slot_i}_{lbl_off}",
                spk124,
                amt124,
                make_tx124(st_c),
                expected=exp_clamp,
            )

    raw_mi0 = stack124[pos124[("mi", 0)]]
    require(len(raw_mi0) == 1, "len(raw_mi0) == 1")
    for blen, exp_nm in [(2, True), (3, True), (4, True), (5, False)]:
        st_nm = list(stack124)
        st_nm[pos124[("mi", 0)]] = raw_mi0 + b"\x00" * (blen - 1)
        add("11_legacy124_tamper", f"scalar_mi0_nonminimal_{blen}b", spk124, amt124, make_tx124(st_nm), expected=exp_nm)

    st_mi3_5b = list(stack124)
    st_mi3_5b[pos124[("mi", 3)]] = stack124[pos124[("mi", 3)]] + b"\x00" * 3
    require(len(st_mi3_5b[pos124[("mi", 3)]]) == 5, "mi_3 index must have 5 bytes")
    add("11_legacy124_tamper", "scalar_mi3_nonminimal_5b_fail", spk124, amt124, make_tx124(st_mi3_5b), expected=False)

    for slot_i, floor_depth in [(1, 2 * lock124.K), (2, 2 * lock124.K - 4), (3, 2 * lock124.K - 8)]:
        st_fl = list(stack124)
        st_fl[pos124[("mi", slot_i)]] = encode_num(floor_depth)
        add(
            "11_legacy124_tamper",
            f"scalar_mi{slot_i}_target_floor_0x42",
            spk124,
            amt124,
            make_tx124(st_fl),
            expected=False,
        )
    for tgt_lbl, tgt_d in [("aux_J1_depth1", 1), ("aux_C2_depth2", 2)]:
        st_aux = list(stack124)
        st_aux[pos124[("mi", 1)]] = encode_num(tgt_d)
        add("11_legacy124_tamper", f"scalar_mi1_target_{tgt_lbl}", spk124, amt124, make_tx124(st_aux), expected=False)

    for slot_i in (1, 2, 3):
        st_aneg = list(stack124)
        st_aneg[pos124[("idx", slot_i, 0)]] = b"\x81"
        add("11_legacy124_tamper", f"aux_idx_{slot_i}_0_neg1", spk124, amt124, make_tx124(st_aneg), expected=False)

    # Slot 1 k=0 stack depths: 0=idx_{1,0}, 1=Sc_1, 2=OP_0, 3..414=aux, 415=FLOOR, 416..563=P, 564..565=B_0/S_0
    for aux_lbl, aux_depth in [
        ("zero_self", 0),
        ("copy_Sc1", 1),
        ("msig_dummy_op0", 2),
        ("dummy_sig_J102", 206),
        ("floor_0x42", 415),
        ("scalar_P1_0", 416),
        ("scalar_P2_0", 452),
        ("scalar_P0_0", 535),
        ("retained_B0", 564),
        ("retained_S0", 565),
        ("witness_open1_0", 572),
        ("witness_B1", 577),
        ("witness_bottom_mi3", 614),
        ("oob_eq_stack_615", 615),
    ]:
        st_at = list(stack124)
        st_at[pos124[("idx", 1, 0)]] = encode_num(aux_depth)
        add("11_legacy124_tamper", f"aux_idx_1_0_{aux_lbl}", spk124, amt124, make_tx124(st_at), expected=False)

    for ret_lbl, ret_d in [("retained_B1", 563), ("retained_S1", 564)]:
        st_r2 = list(stack124)
        st_r2[pos124[("idx", 2, 0)]] = encode_num(ret_d)
        add("11_legacy124_tamper", f"aux_idx_2_0_{ret_lbl}", spk124, amt124, make_tx124(st_r2), expected=False)

    # Smuggle C_{102} and 9B DER J_1 into witness slots S_3/mi_3 so idx_{1,0}=613 passes opening hash & rolls J_1
    st_smuggle = list(stack124)
    e1_0 = sol124["subs"][0][0]
    st_smuggle[pos124[("S", 3)]] = lock124.coms[e1_0 - 1]
    st_smuggle[pos124[("mi", 3)]] = lock124.J[0]
    st_smuggle[pos124[("idx", 1, 0)]] = encode_num(613)
    add("11_legacy124_tamper", "aux_idx_1_0_witness_smuggle_C_and_J", spk124, amt124, make_tx124(st_smuggle), expected=False)

    st_dup_intra = list(stack124)
    st_dup_intra[pos124[("idx", 1, 1)]] = encode_num(decode_num(stack124[pos124[("idx", 1, 0)]]) + 1)
    st_dup_intra[pos124[("open", 1, 1)]] = stack124[pos124[("open", 1, 0)]]
    add("11_legacy124_tamper", "aux_reuse_within_slot1", spk124, amt124, make_tx124(st_dup_intra), expected=False)

    open_1_0 = stack124[pos124[("open", 1, 0)]]
    open_2_0 = stack124[pos124[("open", 2, 0)]]
    e2_0 = sol124["subs"][1][0]
    for reuse_lbl, dst_slot, ent_id, fwd_open in [
        ("slot2_reuses_slot1_fwd_sha256", 2, e1_0, hashlib.sha256(open_1_0).digest()),
        ("slot3_reuses_slot1_fwd_sha256d", 3, e1_0, hashlib.sha256(hashlib.sha256(open_1_0).digest()).digest()),
        ("slot3_reuses_slot2_fwd_sha256", 3, e2_0, hashlib.sha256(open_2_0).digest()),
        ("slot2_reuses_slot1_unhashed", 2, e1_0, open_1_0),
    ]:
        st_xr = list(stack124)
        st_xr[pos124[("idx", dst_slot, 0)]] = encode_num(lock124.entry_depth(sol124, dst_slot, ent_id))
        st_xr[pos124[("open", dst_slot, 0)]] = fwd_open
        add("11_legacy124_tamper", f"aux_{reuse_lbl}", spk124, amt124, make_tx124(st_xr), expected=False)

    raw_idx10 = stack124[pos124[("idx", 1, 0)]]
    require(len(raw_idx10) == 2, "len(raw_idx10) == 2")
    for blen, exp_anm in [(3, True), (4, True), (5, False)]:
        st_anm = list(stack124)
        st_anm[pos124[("idx", 1, 0)]] = raw_idx10 + b"\x00" * (blen - 2)
        add("11_legacy124_tamper", f"aux_idx_1_0_nonminimal_{blen}b", spk124, amt124, make_tx124(st_anm), expected=exp_anm)

    for slot_i in (1, 2, 3):
        st_op = list(stack124)
        wi = pos124[("open", slot_i, 0)]
        ba = bytearray(st_op[wi])
        ba[len(ba) // 2] ^= 0x01
        st_op[wi] = bytes(ba)
        add("11_legacy124_tamper", f"bitflip_open_{slot_i}_0", spk124, amt124, make_tx124(st_op), expected=False)

    for sub_lbl, sub_val in [("20b_hash", b"\x42" * 20), ("0x30_der_key", stack124[pos124[("cosig",)]])]:
        for target_lbl, key_tup in [
            ("pub_1_0", ("pub", 1, 0)),
            ("pub_3_3", ("pub", 3, 3)),
            ("A_0", ("A", 0)),
            ("B_0", ("B", 0)),
            ("A_1", ("A", 1)),
            ("B_2", ("B", 2)),
        ]:
            st_tc = list(stack124)
            st_tc[pos124[key_tup]] = sub_val
            add(
                "11_legacy124_tamper",
                f"type_confuse_{target_lbl}_{sub_lbl}",
                spk124,
                amt124,
                make_tx124(st_tc),
                expected=False,
            )

    def _to_hybrid(comp_pk, valid_parity=True):
        pt = ecc.decompress(comp_pk)
        require(pt is not None, "pt is not None")
        odd = bool(pt[1] & 1)
        pfx = (0x07 if odd else 0x06) if valid_parity else (0x06 if odd else 0x07)
        return bytes([pfx]) + pt[0].to_bytes(32, "big") + pt[1].to_bytes(32, "big")

    for target_lbl, key_tup in [
        ("pub_1_0", ("pub", 1, 0)),
        ("pub_2_3", ("pub", 2, 3)),
        ("A_0", ("A", 0)),
        ("B_0", ("B", 0)),
        ("A_2", ("A", 2)),
        ("B_3", ("B", 3)),
    ]:
        for parity_lbl, is_ok in [("valid_parity", True), ("wrong_parity", False)]:
            st_hy = list(stack124)
            st_hy[pos124[key_tup]] = _to_hybrid(st_hy[pos124[key_tup]], valid_parity=is_ok)
            add(
                "11_legacy124_tamper",
                f"hybrid_{target_lbl}_{parity_lbl}",
                spk124,
                amt124,
                make_tx124(st_hy),
                expected=is_ok,
            )

    st_all20_hyb = list(stack124)
    for lbl, wi in pos124.items():
        if lbl[0] in ("A", "B", "pub"):
            st_all20_hyb[wi] = _to_hybrid(st_all20_hyb[wi], valid_parity=True)
    add("11_legacy124_tamper", "hybrid_all_20_witness_pubkeys_valid", spk124, amt124, make_tx124(st_all20_hyb), expected=True)

    for slot_i in range(4):
        st_sf = list(stack124)
        wi_s = pos124[("S", slot_i)]
        ba_s = bytearray(st_sf[wi_s])
        ba_s[-3] ^= 0x01
        st_sf[wi_s] = bytes(ba_s)
        add("11_legacy124_tamper", f"bitflip_S{slot_i}", spk124, amt124, make_tx124(st_sf), expected=False)

        st_tf = list(stack124)
        wi_t = pos124[("T", slot_i)]
        ba_t = bytearray(st_tf[wi_t])
        ba_t[-3] ^= 0x01
        st_tf[wi_t] = bytes(ba_t)
        add("11_legacy124_tamper", f"bitflip_T{slot_i}", spk124, amt124, make_tx124(st_tf), expected=False)

    st_s0_nonstrict = list(stack124)
    st_s0_nonstrict[pos124[("S", 0)]] = non_strict_probe
    add("11_legacy124_tamper", "nonstrict_der_S0_aborts", spk124, amt124, make_tx124(st_s0_nonstrict), expected=False)

    for slot_i in (0, 1):
        wi_t = pos124[("T", slot_i)]
        st_short = list(stack124)
        st_short[wi_t] = st_short[wi_t][:-1]  # D_i - 1 = 55B
        add("11_legacy124_tamper", f"len_T{slot_i}_D_minus_1", spk124, amt124, make_tx124(st_short), expected=False)

        st_long = list(stack124)
        st_long[wi_t] = st_long[wi_t] + b"\x01"  # D_i + 1 = 57B
        add("11_legacy124_tamper", f"len_T{slot_i}_D_plus_1", spk124, amt124, make_tx124(st_long), expected=False)

    st_cosig_empty = list(stack124)
    st_cosig_empty[pos124[("cosig",)]] = b""
    add("11_legacy124_tamper", "cosig_empty_fail", spk124, amt124, make_tx124(st_cosig_empty), expected=False)

    st_cosig_flip = list(stack124)
    ba_cs = bytearray(st_cosig_flip[pos124[("cosig",)]])
    ba_cs[len(ba_cs) // 2] ^= 0x01
    st_cosig_flip[pos124[("cosig",)]] = bytes(ba_cs)
    add("11_legacy124_tamper", "cosig_bitflip_fail", spk124, amt124, make_tx124(st_cosig_flip), expected=False)

    rc, sc, htc = ecc.parse_der(stack124[pos124[("cosig",)]])
    st_cosig_highs = list(stack124)
    st_cosig_highs[pos124[("cosig",)]] = ecc.der(rc, ecc.N - sc, htc)
    add("11_legacy124_tamper", "cosig_high_s_consensus_valid", spk124, amt124, make_tx124(st_cosig_highs), expected=True)

    # Legacy FindAndDelete collision attacks: S_0 / T_0 matching embedded 9-byte J_e pushes in scriptPubKey
    tx124_ref = make_tx124(stack124)
    j0_124 = lock124.J[0]
    require(push(j0_124) in spk124, "push(j0_124) in spk124")
    z_scr124_del_j0 = full_legacy_digest(tx124_ref, 0, strip_separators(find_and_delete(spk124, j0_124)), 0x01)
    forged_key_j0 = legacy._dummy_key(j0_124, z_scr124_del_j0)

    st_fd_s0 = list(stack124)
    st_fd_s0[pos124[("S", 0)]] = j0_124
    st_fd_s0[pos124[("A", 0)]] = forged_key_j0
    add("11_legacy124_tamper", "findanddelete_S0_eq_J0_forged_A0", spk124, amt124, make_tx124(st_fd_s0), expected=False)

    st_fd_t0 = list(stack124)
    st_fd_t0[pos124[("T", 0)]] = j0_124
    st_fd_t0[pos124[("B", 0)]] = forged_key_j0
    add("11_legacy124_tamper", "findanddelete_T0_eq_J0_forged_B0", spk124, amt124, make_tx124(st_fd_t0), expected=False)

    # Synthetic 4-slot legacyFourScript with D_0 = 9 so |T_0| == |J_0| == 9 passes OP_SIZE 9 OP_EQUALVERIFY
    syn_scoms = [[hashlib.sha256(f"syn-s-{i}".encode()).digest()[:20]] for i in range(4)]
    syn_coms = [hashlib.sha256(f"syn-c-{e}".encode()).digest()[:20] for e in range(4)]
    syn_lock = _bare_legacy_lock((9, 56, 56, 56), (1, 1, 1), pub_comp_even, syn_scoms, syn_coms)
    syn_labels = syn_lock.witness_labels()
    syn_pos = {lbl: idx for idx, lbl in enumerate(syn_labels)}
    _, amt_syn, tx_syn = make_legacy_spend(syn_lock.script, b"")
    z_syn_cosig = full_legacy_digest(tx_syn, 0, strip_separators(syn_lock.script), 0x01)
    z_syn_del_j1 = full_legacy_digest(tx_syn, 0, strip_separators(find_and_delete(syn_lock.script, syn_lock.J[1])), 0x01)
    z_syn_del_j0 = full_legacy_digest(tx_syn, 0, strip_separators(find_and_delete(syn_lock.script, syn_lock.J[0])), 0x01)
    syn_items = [b""] * len(syn_labels)
    syn_items[syn_pos[("cosig",)]] = ecc.der(*ecc.sign(sk_even, z_syn_cosig), 0x01)
    syn_items[syn_pos[("S", 0)]] = syn_lock.J[1]
    syn_items[syn_pos[("A", 0)]] = legacy._dummy_key(syn_lock.J[1], z_syn_del_j1)
    syn_items[syn_pos[("T", 0)]] = syn_lock.J[0]
    syn_items[syn_pos[("B", 0)]] = legacy._dummy_key(syn_lock.J[0], z_syn_del_j0)
    tx_syn.inputs[0].script_sig = b"".join(push(x) for x in syn_items)
    add(
        "11_legacy124_tamper",
        "findanddelete_synth_leg4_D0_9_S0_J1_T0_J0",
        syn_lock.script,
        amt_syn,
        tx_syn,
        expected=False,
    )

    # Consensus-observable synthetic Legacy FindAndDelete collision pair: S_0 == J_0 & T_0 == J_1 match embedded 9B J_e pushes
    c0_20 = hashlib.sha256(b"fd-c0").digest()[:20]
    c1_20 = hashlib.sha256(b"fd-c1").digest()[:20]
    v_fd_slice = (
        push(syn_lock.J[0])
        + push(c0_20)
        + bytes([OP_2DROP])
        + push(syn_lock.J[1])
        + push(c1_20)
        + bytes([OP_2DROP, OP_SIZE])
        + num(9)
        + bytes([OP_EQUALVERIFY, OP_SWAP, OP_CHECKSIGVERIFY, OP_1])
    )
    scr_fd_coll = bytes([OP_DEPTH]) + num(4) + bytes([OP_EQUALVERIFY, OP_CHECKSIGVERIFY, OP_CODESEPARATOR]) + v_fd_slice
    _, amt_fdc, tx_fdc_ok = make_legacy_spend(scr_fd_coll, b"")
    a0_del = legacy._dummy_key(
        syn_lock.J[0], full_legacy_digest(tx_fdc_ok, 0, strip_separators(find_and_delete(scr_fd_coll, syn_lock.J[0])), 0x01)
    )
    b0_del = legacy._dummy_key(
        syn_lock.J[1], full_legacy_digest(tx_fdc_ok, 0, strip_separators(find_and_delete(v_fd_slice, syn_lock.J[1])), 0x01)
    )
    tx_fdc_ok.inputs[0].script_sig = push(b0_del) + push(syn_lock.J[1]) + push(syn_lock.J[0]) + push(a0_del)
    add(
        "11_legacy124_tamper",
        "findanddelete_synth_S0_T0_embedded_J_deleted_pass",
        scr_fd_coll,
        amt_fdc,
        tx_fdc_ok,
        expected=True,
    )

    _, amt_fdc2, tx_fdc_bad = make_legacy_spend(scr_fd_coll, b"")
    a0_nodel = legacy._dummy_key(syn_lock.J[0], full_legacy_digest(tx_fdc_bad, 0, strip_separators(scr_fd_coll), 0x01))
    b0_nodel = legacy._dummy_key(syn_lock.J[1], full_legacy_digest(tx_fdc_bad, 0, strip_separators(v_fd_slice), 0x01))
    tx_fdc_bad.inputs[0].script_sig = push(b0_nodel) + push(syn_lock.J[1]) + push(syn_lock.J[0]) + push(a0_nodel)
    add(
        "11_legacy124_tamper",
        "findanddelete_synth_S0_T0_embedded_J_undeleted_fail",
        scr_fd_coll,
        amt_fdc2,
        tx_fdc_bad,
        expected=False,
    )

    return records, cat_counts, pinned


# ---------------------------------------------------------------------------
# Part 2: Mutation-Testing Harness inside tempfile.TemporaryDirectory()
# ---------------------------------------------------------------------------


def _extract_segwit_emitter_defs(lean_src):
    """Extract the verbatim emitter definitions from SegwitBytecode.lean (no translation, no eval)."""
    start_marker = "namespace PQSB.Script"
    end_marker = "/-! ### Post-`OP_CODESEPARATOR` script slices"
    s_idx = lean_src.find(start_marker)
    e_idx = lean_src.find(end_marker)
    if s_idx < 0 or e_idx < 0 or e_idx <= s_idx:
        raise RuntimeError("SegwitBytecode.lean markers not found")
    return lean_src[s_idx + len(start_marker) : e_idx]


def _eval_mutants_with_lean(lake_bin, tmpdir, named_sources, coms, pub, limits, p_pins):
    """Compile and evaluate verbatim mutated Lean emitter sources via `lake env lean --run` in tmpdir."""
    coms_lean = ", ".join(f'"{c.hex()}"' for c in coms)
    lims_lean = ", ".join(str(x) for x in limits)
    lines = [
        "import PQSB.Script.Core",
        "import ScriptConformance.Hex",
        "open PQSB.Script",
        "open ScriptConformance.Hex",
        "set_option linter.unusedVariables false",
        "",
    ]
    for label, src in named_sources:
        body = _extract_segwit_emitter_defs(src)
        lines.append(f"namespace Mut_{label}")
        lines.append(body)
        lines.append(f"end Mut_{label}")
        lines.append("")

    lines.append("def main : IO Unit := do")
    lines.append(f"  let comHexes : Array String := #[{coms_lean}]")
    lines.append("  let mut comArr : Array ByteArray := Array.mkEmpty comHexes.size")
    lines.append("  for h in comHexes do")
    lines.append("    match fromHex h with")
    lines.append("    | some b => comArr := comArr.push b")
    lines.append('    | none => throw (IO.userError "bad com hex")')
    lines.append(f'  let some pub := fromHex "{pub.hex()}" | throw (IO.userError "bad pub hex")')
    lines.append(f"  let limArr : Array Nat := #[{lims_lean}]")
    lines.append(f"  let coms : Fin {len(coms)} → ByteArray := fun j => comArr[j.val]!")
    lines.append(f"  let limits : Fin {len(limits)} → Nat := fun i => limArr[i.val]!")
    for label, _ in named_sources:
        lines.append(
            f'  IO.println s!"{label} {{toHex (Mut_{label}.segwitPinScript coms pub limits {p_pins})}}"'
        )

    driver_path = os.path.join(tmpdir, "EvalMutants.lean")
    with open(driver_path, "w") as f:
        f.write("\n".join(lines) + "\n")

    proc = subprocess.run(
        [lake_bin, "env", "lean", "--run", driver_path],
        cwd=os.path.join(REPO_ROOT, "pqsb-lean"),
        capture_output=True,
        timeout=180,
        shell=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"lake env lean --run failed ({proc.returncode}):\n"
            f"stdout={proc.stdout[:500]!r}\nstderr={proc.stderr[:500]!r}"
        )
    return parse_mutant_records(proc.stdout, [lbl for lbl, _ in named_sources])


def run_mutation_suite(qsb_verify, lean_bin, lake_bin):
    """Seed 12 single-point mutations into copies of SegwitBytecode.lean inside tempfile.TemporaryDirectory().

    Every mutant is compiled and evaluated by Lean 4 (`lake env lean --run`) inside `TemporaryDirectory()`.
    For every mutant, verifies:
      1. Exact unique target match in `SegwitBytecode.lean` (fails closed if source drifts).
      2. Byte-equality conformance (`pqsb-script-check --emit-segwit` / `p2wsh_pins.script_of`) FAILS (RED).
      3. Spend-level conformance on `mainnet/pins-88-1` FAILS (RED) on BOTH `qsb_verify` and
         `pqsb-script-check --batch` (with 100% oracle agreement).
      4. Zero temporary files or workspace modifications remain afterward.
    """
    with open(SEGWIT_BYTECODE_LEAN) as f:
        orig_lean_src = f.read()

    # Load mainnet/pins-88-1 lock parameters and real spend
    with open(os.path.join(MAINNET_DIR, "pins-88-1-funding.hex")) as f:
        ftx = parse_tx(bytes.fromhex(f.read().strip()))
    with open(os.path.join(MAINNET_DIR, "pins-88-1-spend.hex")) as f:
        shex = f.read().strip()
    stx = parse_tx(bytes.fromhex(shex))
    amt88, orig_spk88 = ftx.outputs[stx.inputs[0].vout]
    orig_wit_script = stx.inputs[0].witness[-1]
    orig_wit_args = list(stx.inputs[0].witness[:-1])

    parsed_items = [(o, push_value(o, it)) for o, it in parse_script(orig_wit_script)]
    coms88 = list(reversed([pv for (_, pv) in parsed_items[:79]]))
    pub88 = parsed_items[-2][1]
    limits88, n88, p88 = p2wsh_pins.LEVELS[88]
    require(
        len(coms88) == n88 == 79 and pub88 is not None and len(pub88) == 33,
        "mainnet/pins-88-1: expected 79 commitments and a 33-byte key",
    )

    # Query canonical Lean emitter via pqsb-script-check --emit-segwit
    emit_line = (
        f"{len(coms88)} {len(limits88)} {p88} {pub88.hex()} "
        f"{','.join(c.hex() for c in coms88)} {','.join(str(x) for x in limits88)}\n"
    )
    emit_proc = subprocess.run(
        [lean_bin, "--emit-segwit"],
        input=emit_line.encode("ascii"),
        capture_output=True,
        timeout=30,
        shell=False,
    )
    if emit_proc.returncode != 0:
        raise RuntimeError(f"pqsb-script-check --emit-segwit failed: {emit_proc.stderr!r}")
    canonical_lean_bytes = decode_emitted_script(emit_proc.stdout, "--emit-segwit")
    require(
        canonical_lean_bytes == orig_wit_script == p2wsh_pins.script_of(coms88, pub88, list(limits88), p88),
        "--emit-segwit, the mainnet/pins-88-1 witness script and p2wsh_pins.script_of must agree",
    )

    mutations = [
        (
            "M01_pin_pick_to_roll",
            "let s1 := encodeSmallInt base ++ ByteArray.mk #[OP_PICK, OP_ROLL]",
            "let s1 := encodeSmallInt base ++ ByteArray.mk #[OP_ROLL, OP_ROLL]",
        ),
        (
            "M02_shift_pinned_pick_depth_plus1",
            "let s1 := encodeSmallInt base ++ ByteArray.mk #[OP_PICK, OP_ROLL]",
            "let s1 := encodeSmallInt (base + 1) ++ ByteArray.mk #[OP_PICK, OP_ROLL]",
        ),
        (
            "M03_shift_unpinned_roll_depth_minus1",
            "let s1 := encodeSmallInt base ++ ByteArray.mk #[OP_ROLL, OP_ROLL]",
            "let s1 := encodeSmallInt (base - 1) ++ ByteArray.mk #[OP_ROLL, OP_ROLL]",
        ),
        (
            "M04_drop_pinned_opening_hash160_check",
            "let s2 := encodeSmallInt (base + 2) ++ ByteArray.mk #[OP_PICK, OP_HASH160, OP_EQUALVERIFY]",
            "let s2 := encodeSmallInt (base + 2) ++ ByteArray.mk #[OP_PICK, OP_2DROP]",
        ),
        (
            "M05_drop_pin_neighbor_offset_op_add",
            "let s4 := if i == 0 then ByteArray.empty else encodeSmallInt i ++ ByteArray.mk #[OP_ADD]",
            "let s4 := ByteArray.empty",
        ),
        (
            "M06_swap_tag_ripemd160_to_hash160",
            "ByteArray.mk #[OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY]",
            "ByteArray.mk #[OP_ROLL, OP_HASH160, OP_EQUALVERIFY]",
        ),
        (
            "M07_drop_tag_commitment_equalverify",
            "ByteArray.mk #[OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY]",
            "ByteArray.mk #[OP_ROLL, OP_2DROP]",
        ),
        (
            "M08_drop_short_sig_op_size_limit",
            "encodeSmallInt 3 ++ ByteArray.mk #[OP_PICK, OP_SIZE] ++ encodeSmallInt limit ++\n"
            "  ByteArray.mk #[OP_EQUALVERIFY, OP_OVER, OP_CHECKSIGVERIFY]",
            "ByteArray.mk #[OP_OVER, OP_CHECKSIGVERIFY]",
        ),
        (
            "M09_drop_gate_op_codeseparator",
            "segwitGateBeforeSep limit ++ ByteArray.mk #[OP_CODESEPARATOR] ++ segwitGateAfterSep",
            "segwitGateBeforeSep limit ++ segwitGateAfterSep",
        ),
        (
            "M10_drop_ordinary_cosig_check",
            "encodePush pub ++ ByteArray.mk #[OP_CHECKSIG]",
            "ByteArray.mk #[OP_DROP, OP_1]",
        ),
        (
            "M11_unreverse_push_coms",
            "concatBytes ((List.finRange N).reverse.map fun j => encodePush (coms j))",
            "concatBytes ((List.finRange N).map fun j => encodePush (coms j))",
        ),
        (
            "M12_drop_pool_all_single_drop",
            "ByteArray.mk (Array.replicate (rem / 2) OP_2DROP ++ Array.replicate (rem % 2) OP_DROP)",
            "ByteArray.mk (Array.replicate rem OP_DROP)",
        ),
    ]

    kill_table = []
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp_path_check = tmpdir
        named_sources = [("control", orig_lean_src)]
        for mut_id, target, replacement in mutations:
            count = orig_lean_src.count(target)
            if count != 1:
                raise RuntimeError(f"mutation {mut_id} target matched {count} times (expected 1): {target!r}")
            mut_src = orig_lean_src.replace(target, replacement, 1)
            mut_lean_file = os.path.join(tmpdir, f"{mut_id}_SegwitBytecode.lean")
            with open(mut_lean_file, "w") as f:
                f.write(mut_src)
            named_sources.append((mut_id, mut_src))

        emitted = _eval_mutants_with_lean(lake_bin, tmpdir, named_sources, coms88, pub88, list(limits88), p88)
        if emitted["control"] != canonical_lean_bytes:
            raise AssertionError("unmutated Lean SegwitBytecode.lean diverged from pqsb-script-check --emit-segwit")

        for mut_id, _, _ in mutations:
            mut_script = emitted[mut_id]

            # Gate A: Emitter byte-equality check MUST go RED
            emit_killed = (mut_script != canonical_lean_bytes) and (
                mut_script != p2wsh_pins.script_of(coms88, pub88, list(limits88), p88)
            )
            if not emit_killed:
                raise AssertionError(f"SURVIVED emitter byte-equality check: {mut_id}")

            # Gate B: Spend conformance checks via qsb_verify & pqsb-script-check --batch
            tx_locked = parse_tx(bytes.fromhex(shex))
            tx_locked.inputs[0].witness = list(orig_wit_args) + [mut_script]

            refund_spk = b"\x00\x20" + hashlib.sha256(mut_script).digest()
            tx_refund_valid = parse_tx(bytes.fromhex(shex))
            tx_refund_valid.inputs[0].witness = list(orig_wit_args) + [mut_script]

            tx_refund_badsig = parse_tx(bytes.fromhex(shex))
            bad_args = list(orig_wit_args)
            bad_args[0] = b""
            tx_refund_badsig.inputs[0].witness = bad_args + [mut_script]

            batch = [
                (f"{mut_id}/locked_spk", orig_spk88.hex(), amt88, tx_locked.serialize().hex(), 0),
                (f"{mut_id}/refund_valid_wit", refund_spk.hex(), amt88, tx_refund_valid.serialize().hex(), 0),
                (f"{mut_id}/refund_empty_cosig", refund_spk.hex(), amt88, tx_refund_badsig.serialize().hex(), 0),
            ]
            q_out = run_verifier_batch(qsb_verify, [], batch)
            l_out = run_verifier_batch(lean_bin, ["--batch"], batch)
            if q_out != l_out:
                raise AssertionError(f"Oracle mismatch during mutation {mut_id}: qsb_verify={q_out}, lean={l_out}")

            locked_killed = not q_out[0]
            vm_exec_killed = (q_out[1] is not True) or (q_out[2] is not False)
            if not (locked_killed and vm_exec_killed):
                raise AssertionError(
                    f"SURVIVED spend conformance check: {mut_id} (q_out={q_out}, emit_killed={emit_killed})"
                )
            kill_table.append((mut_id, len(mut_script), emit_killed, locked_killed, vm_exec_killed, tuple(q_out)))

    if os.path.exists(tmp_path_check):
        raise AssertionError(f"TemporaryDirectory leaked at {tmp_path_check}")
    return kill_table


def _extract_legacy_emitter_defs(lean_src):
    """Extract the verbatim emitter definitions from LegacyBytecode.lean (no translation, no eval)."""
    start_marker = "namespace PQSB.Script"
    end_marker = "theorem legacyFourScript_extract_zero"
    s_idx = lean_src.find(start_marker)
    e_idx = lean_src.find(end_marker)
    if s_idx < 0 or e_idx < 0 or e_idx <= s_idx:
        raise RuntimeError("LegacyBytecode.lean markers not found")
    return lean_src[s_idx + len(start_marker) : e_idx]


def _format_legacy_emit_line(lock):
    return " ".join(
        [
            ",".join(str(x) for x in lock.D),
            ",".join(str(x) for x in lock.t),
            str(lock.K),
            ",".join(str(x) for x in lock.Ns),
            lock.pub.hex(),
            ",".join(c.hex() for v in lock.scoms for c in v),
            ",".join(c.hex() for c in lock.coms),
            ",".join(j.hex() for j in lock.J),
        ]
    )


def _eval_legacy_mutants_with_lean(lake_bin, tmpdir, named_sources, lock):
    """Compile and evaluate verbatim mutated LegacyBytecode.lean sources via `lake env lean --run` in tmpdir."""
    params_path = os.path.join(tmpdir, "legacy_params.txt")
    with open(params_path, "w") as f:
        f.write(_format_legacy_emit_line(lock) + "\n")

    lines = [
        "import PQSB.Script.SegwitBytecode",
        "import ScriptConformance.Hex",
        "open PQSB.Script",
        "open ScriptConformance.Hex",
        "set_option linter.unusedVariables false",
        "",
    ]
    for label, src in named_sources:
        body = _extract_legacy_emitter_defs(src)
        lines.append(f"namespace Mut_{label}")
        lines.append(body)
        lines.append(f"end Mut_{label}")
        lines.append("")

    lines.extend(
        [
            "private def parseNatArr (s : String) : IO (Array Nat) := do",
            "  let mut out : Array Nat := #[]",
            '  for x in s.splitOn "," do',
            "    match x.toNat? with",
            "    | some n => out := out.push n",
            '    | none => throw (IO.userError "bad nat")',
            "  return out",
            "",
            "private def parseHexArr (s : String) : IO (Array ByteArray) := do",
            "  let mut out : Array ByteArray := #[]",
            '  for x in s.splitOn "," do',
            "    match fromHex x with",
            "    | some b => out := out.push b",
            '    | none => throw (IO.userError "bad hex")',
            "  return out",
            "",
            "def main (args : List String) : IO Unit := do",
            '  let some pfile := args.head? | throw (IO.userError "missing params file")',
            "  let raw ← IO.FS.readFile pfile",
            '  let parts := (raw.trimAscii.toString.splitOn " ").filter (fun s => !s.isEmpty)',
            '  if parts.length != 8 then throw (IO.userError "expected 8 fields")',
            "  let ds ← parseNatArr parts[0]!",
            "  let ts ← parseNatArr parts[1]!",
            '  let some k := parts[2]!.toNat? | throw (IO.userError "bad K")',
            "  let ns ← parseNatArr parts[3]!",
            '  let some pub := fromHex parts[4]! | throw (IO.userError "bad pub")',
            "  let scalars ← parseHexArr parts[5]!",
            "  let auxs ← parseHexArr parts[6]!",
            "  let dummies ← parseHexArr parts[7]!",
            "  let nsF : Fin 4 → Nat := fun i => ns[i.val]!",
            "  let offset (i : Fin 4) : Nat := ((List.finRange 4).filter (· < i)).foldl (fun a m => a + nsF m) 0",
        ]
    )
    for label, _ in named_sources:
        lines.extend(
            [
                f"  let p_{label} : Mut_{label}.LegacyParams := {{",
                "    D := fun i => ds[i.val]!",
                "    t := fun j => ts[j.val]!",
                "    K := k",
                "    Ns := nsF",
                "    scalarCom := fun i j => scalars[offset i + j.val]!",
                "    auxCom := fun e => auxs[e.val]!",
                "    dummySig := fun e => dummies[e.val]!",
                "    pub := pub }",
                f'  IO.println s!"{label} {{toHex (Mut_{label}.legacyFourScript p_{label})}}"',
            ]
        )

    driver_path = os.path.join(tmpdir, "EvalLegacyMutants.lean")
    with open(driver_path, "w") as f:
        f.write("\n".join(lines) + "\n")

    proc = subprocess.run(
        [lake_bin, "env", "lean", "--run", driver_path, params_path],
        cwd=os.path.join(REPO_ROOT, "pqsb-lean"),
        capture_output=True,
        timeout=180,
        shell=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"lake env lean --run (Legacy) failed ({proc.returncode}):\n"
            f"stdout={proc.stdout[:500]!r}\nstderr={proc.stderr[:500]!r}"
        )
    return parse_mutant_records(proc.stdout, [lbl for lbl, _ in named_sources])


def run_legacy_mutation_suite(qsb_verify, lean_bin, lake_bin):
    """Seed 12 single-point mutations into copies of LegacyBytecode.lean inside tempfile.TemporaryDirectory()."""
    with open(LEGACY_BYTECODE_LEAN) as f:
        orig_lean_src = f.read()

    lock124, orig_spk124, amt124, shex124, stack124, pos124, _ = _load_mainnet_legacy124()

    emit_proc = subprocess.run(
        [lean_bin, "--emit-legacy"],
        input=(_format_legacy_emit_line(lock124) + "\n").encode("ascii"),
        capture_output=True,
        timeout=60,
        shell=False,
    )
    if emit_proc.returncode != 0:
        raise RuntimeError(f"pqsb-script-check --emit-legacy failed: {emit_proc.stderr!r}")
    canonical_lean_bytes = decode_emitted_script(emit_proc.stdout, "--emit-legacy")
    require(
        canonical_lean_bytes == orig_spk124 == lock124.script,
        "--emit-legacy, the mainnet/legacy-124-1 scriptPubKey and Lock._layout must agree",
    )

    tx_empty_cosig = parse_tx(bytes.fromhex(shex124))
    st_empty = list(stack124)
    st_empty[pos124[("cosig",)]] = b""
    tx_empty_cosig.inputs[0].script_sig = b"".join(push(x) for x in st_empty)
    shex124_empty_cosig = tx_empty_cosig.serialize().hex()

    tx_bad_cosig = parse_tx(bytes.fromhex(shex124))
    st_bad = list(stack124)
    ba_cs = bytearray(st_bad[pos124[("cosig",)]])
    ba_cs[len(ba_cs) // 2] ^= 0x01
    st_bad[pos124[("cosig",)]] = bytes(ba_cs)
    tx_bad_cosig.inputs[0].script_sig = b"".join(push(x) for x in st_bad)
    shex124_bad_cosig = tx_bad_cosig.serialize().hex()

    mutations = [
        (
            "L01_shift_expected_stack_len_plus1",
            "def expectedStackLen : ℕ := 21 + 3 * (params.t 0 + params.t 1 + params.t 2)",
            "def expectedStackLen : ℕ := 22 + 3 * (params.t 0 + params.t 1 + params.t 2)",
        ),
        (
            "L02_drop_op_depth_equalverify",
            "ByteArray.mk #[OP_DEPTH] ++ encodeSmallInt params.expectedStackLen ++\n"
            "  ByteArray.mk #[OP_EQUALVERIFY]",
            "ByteArray.mk #[OP_DEPTH] ++ encodeSmallInt params.expectedStackLen ++\n"
            "  ByteArray.mk #[OP_2DROP]",
        ),
        (
            "L03_alter_floor_byte_0x43",
            "def legFloor : ByteArray := ByteArray.mk #[0x42]",
            "def legFloor : ByteArray := ByteArray.mk #[0x43]",
        ),
        (
            "L04_omit_floor_push",
            "encodePush legFloor ++ legPushAux params",
            "legPushAux params",
        ),
        (
            "L05_remove_scalar_op_min_clamp",
            "encodeSmallInt c ++\n  ByteArray.mk #[OP_MIN, OP_ROLL]",
            "ByteArray.mk #[OP_ROLL]",
        ),
        (
            "L06_loosen_scalar_bound_plus1",
            "def scalarBound (m : ℕ) : ℕ := (2 * params.K - params.auxUsed m) + params.scalUpTo m - m",
            "def scalarBound (m : ℕ) : ℕ := (2 * params.K - params.auxUsed m) + params.scalUpTo m - m + 1",
        ),
        (
            "L07_drop_ordinary_cosig_check",
            "encodePush params.pub ++ ByteArray.mk #[OP_CHECKSIGVERIFY]",
            "ByteArray.mk #[OP_DROP]",
        ),
        (
            "L08_break_open_ops_slot1_to_hash160",
            "| 0 => ByteArray.mk #[OP_SHA256, OP_HASH160]",
            "| 0 => ByteArray.mk #[OP_HASH160]",
        ),
        (
            "L09_break_open_ops_slot3_to_hash160",
            "| 2 => ByteArray.mk #[OP_RIPEMD160]",
            "| 2 => ByteArray.mk #[OP_HASH160]",
        ),
        (
            "L10_drop_slot0_op_codeseparator",
            "legHead params ++ legSlot0Before (params.D 0) ++ ByteArray.mk #[OP_CODESEPARATOR]",
            "legHead params ++ legSlot0Before (params.D 0)",
        ),
        (
            "L11_drop_late_op_codeseparator",
            "ByteArray.mk #[OP_CODESEPARATOR] ++ legLateBody params j",
            "legLateBody params j",
        ),
        (
            "L12_drop_short_sig_op_size_limit",
            "ByteArray.mk #[OP_PICK, OP_SIZE] ++\n  encodeSmallInt (params.D j.succ) ++ ByteArray.mk #[OP_EQUALVERIFY]",
            "ByteArray.mk #[OP_PICK]",
        ),
    ]

    kill_table = []
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp_path_check = tmpdir
        named_sources = [("control", orig_lean_src)]
        for mut_id, target, replacement in mutations:
            count = orig_lean_src.count(target)
            if count != 1:
                raise RuntimeError(f"legacy mutation {mut_id} target matched {count} times (expected 1): {target!r}")
            mut_src = orig_lean_src.replace(target, replacement, 1)
            mut_lean_file = os.path.join(tmpdir, f"{mut_id}_LegacyBytecode.lean")
            with open(mut_lean_file, "w") as f:
                f.write(mut_src)
            named_sources.append((mut_id, mut_src))

        emitted = _eval_legacy_mutants_with_lean(lake_bin, tmpdir, named_sources, lock124)
        if emitted["control"] != canonical_lean_bytes:
            raise AssertionError("unmutated Lean LegacyBytecode.lean diverged from pqsb-script-check --emit-legacy")

        ctrl_batch = [
            ("control/valid_spend", emitted["control"].hex(), amt124, shex124, 0),
            ("control/empty_cosig", emitted["control"].hex(), amt124, shex124_empty_cosig, 0),
            ("control/bad_cosig", emitted["control"].hex(), amt124, shex124_bad_cosig, 0),
        ]
        ctrl_q = run_verifier_batch(qsb_verify, [], ctrl_batch)
        ctrl_l = run_verifier_batch(lean_bin, ["--batch"], ctrl_batch)
        if ctrl_q != [True, False, False] or ctrl_l != [True, False, False]:
            raise AssertionError(f"unmutated Legacy control unexpected verdicts: qsb={ctrl_q}, lean={ctrl_l}")

        for mut_id, _, _ in mutations:
            mut_script = emitted[mut_id]

            # Gate A: Emitter byte-equality vs --emit-legacy & mainnet/legacy-124-1-funding.hex MUST fail (RED)
            emit_killed = (mut_script != canonical_lean_bytes) and (mut_script != orig_spk124)
            if not emit_killed:
                raise AssertionError(f"SURVIVED legacy emitter byte-equality check: {mut_id}")

            # Gate B: Live spend verification on mainnet/legacy-124-1-spend.hex (+ corrupted-cosig spends) MUST fail (RED)
            batch = [
                (f"{mut_id}/valid_spend", mut_script.hex(), amt124, shex124, 0),
                (f"{mut_id}/empty_cosig", mut_script.hex(), amt124, shex124_empty_cosig, 0),
                (f"{mut_id}/bad_cosig", mut_script.hex(), amt124, shex124_bad_cosig, 0),
            ]
            q_out = run_verifier_batch(qsb_verify, [], batch)
            l_out = run_verifier_batch(lean_bin, ["--batch"], batch)
            if q_out != l_out:
                raise AssertionError(f"Oracle mismatch during legacy mutation {mut_id}: qsb_verify={q_out}, lean={l_out}")

            honest_spend_killed = not q_out[0]
            cosig_corrupt_rejected = (not q_out[1]) and (not q_out[2])
            if not (honest_spend_killed and cosig_corrupt_rejected):
                raise AssertionError(
                    f"SURVIVED legacy spend conformance check: {mut_id} (q_out={q_out}, emit_killed={emit_killed})"
                )
            kill_table.append((mut_id, len(mut_script), emit_killed, honest_spend_killed, cosig_corrupt_rejected, tuple(q_out)))

    if os.path.exists(tmp_path_check):
        raise AssertionError(f"TemporaryDirectory leaked at {tmp_path_check}")
    return kill_table


def main():
    ap = argparse.ArgumentParser(description="Adversarial differential fuzzer & mutation suite for PQSB Lean Script")
    ap.add_argument("--seed", type=int, default=20261207, help="Deterministic PRNG seed")
    ap.add_argument("--qsb-verify", default=None, help="Path to qsb_verify binary")
    ap.add_argument("--lean-bin", default=None, help="Path to pqsb-script-check binary")
    ap.add_argument("--lake-bin", default=None, help="Path to lake binary for real Lean mutation evaluation")
    args = ap.parse_args()

    qsb_verify = resolve_qsb_verify(args.qsb_verify)
    lean_bin = resolve_lean_bin(args.lean_bin)
    lake_bin = resolve_lake_bin(args.lake_bin)

    test_fail_closed_runner()
    test_fail_closed_parsers()
    test_archive_control_mismatch(qsb_verify, lake_bin)
    print("[ok] fail-closed chaos runner unit checks passed")

    records, cat_counts, pinned = build_chaos_corpus(seed=args.seed)
    oracle_res = run_verifier_batch(qsb_verify, [], records)
    lean_res = run_verifier_batch(lean_bin, ["--batch"], records)

    # 1. Verify 100% differential agreement between pqsb-script-check --batch and qsb_verify
    mismatches = []
    for (name, spk, amt, txh, idx), q_ok, l_ok in zip(records, oracle_res, lean_res):
        if q_ok != l_ok:
            mismatches.append((name, q_ok, l_ok, f"{spk} {amt} {txh} {idx}"))
    if mismatches:
        msg = "\n".join(
            f"  {n}: qsb_verify={int(qv)}, lean={int(lv)}\n    {rec}" for n, qv, lv, rec in mismatches[:15]
        )
        raise AssertionError(f"CONSENSUS DISCREPANCY ({len(mismatches)}/{len(records)}):\n{msg}")

    # 2. Verify pinned consensus expectations against qsb_verify
    pinned_failures = []
    for (name, *_), q_ok in zip(records, oracle_res):
        if name in pinned and q_ok != pinned[name]:
            pinned_failures.append((name, pinned[name], q_ok))
    if pinned_failures:
        msg = "\n".join(f"  {n}: expected={exp}, qsb_verify={got}" for n, exp, got in pinned_failures[:15])
        raise AssertionError(f"Pinned expectation mismatch ({len(pinned_failures)}):\n{msg}")

    n_acc = sum(1 for x in oracle_res if x)
    n_rej = len(oracle_res) - n_acc
    print(
        f"[ok] differential fuzzing: {len(records)} adversarial cases "
        f"(accepted={n_acc}, rejected={n_rej}, pinned={len(pinned)}) — 100% agreement with qsb_verify"
    )
    for cat, cnt in sorted(cat_counts.items()):
        print(f"     {cat:24s}: {cnt:4d} cases")

    # 3. Run tempfile.TemporaryDirectory() real-Lean mutation-testing harnesses (SegWit + Legacy)
    kill_table = run_mutation_suite(qsb_verify, lean_bin, lake_bin)
    print(f"[ok] mutation harness: {len(kill_table)}/{len(kill_table)} SegwitBytecode.lean mutants KILLED in TemporaryDirectory:")
    for mut_id, sz, emit_k, lock_k, vm_k, vec in kill_table:
        vstr = "".join(str(int(b)) for b in vec)
        print(f"     KILLED {mut_id:38s} (len={sz}B, emit_red={emit_k}, spk_red={lock_k}, vm_red={vm_k}, vec={vstr})")

    leg_kill_table = run_legacy_mutation_suite(qsb_verify, lean_bin, lake_bin)
    print(
        f"[ok] mutation harness: {len(leg_kill_table)}/{len(leg_kill_table)} LegacyBytecode.lean mutants KILLED in TemporaryDirectory:"
    )
    for mut_id, sz, emit_k, spend_k, cosig_k, vec in leg_kill_table:
        vstr = "".join(str(int(b)) for b in vec)
        print(
            f"     KILLED {mut_id:38s} (len={sz}B, emit_red={emit_k}, spend_red={spend_k}, cosig_rej={cosig_k}, vec={vstr})"
        )

    tot_mut = len(kill_table) + len(leg_kill_table)
    print(
        f"lean_chaos.py: ALL PASSED (fuzz_cases={len(records)}, discrepancies=0, "
        f"segwit_mutations_killed={len(kill_table)}/{len(kill_table)}, "
        f"legacy_mutations_killed={len(leg_kill_table)}/{len(leg_kill_table)}, "
        f"total_mutations_killed={tot_mut}/{tot_mut})"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
