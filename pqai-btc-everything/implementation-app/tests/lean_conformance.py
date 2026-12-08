#!/usr/bin/env python3
"""Fail-closed differential conformance harness for PQSB Lean 4 Bitcoin Script semantics.

Sole consensus oracle of record:
  pqai-btc-everything/implementation-app/verifier/target/release/qsb_verify (VERIFY_ALL_PRE_TAPROOT)

Secondary model check:
  qsb2/model.py (compared ONLY on its modeled subset: ht == 1, len(num) <= 4, non-hybrid 0x02/0x03/0x04).
"""
import argparse
import hashlib
import os
import re
import struct
import subprocess
import sys
import tempfile

APP_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO_ROOT = os.path.dirname(os.path.dirname(APP_DIR))
sys.path.insert(0, APP_DIR)

from qsb2 import ecc, legacy, legacy_four, model, p2wsh_pins  # noqa: E402
from qsb2.script import (  # noqa: E402
    OP_0,
    OP_1,
    OP_ADD,
    OP_CHECKMULTISIG,
    OP_CHECKMULTISIGVERIFY,
    OP_CHECKSIG,
    OP_DROP,
    OP_DUP,
    OP_MIN,
    OP_PICK,
    parse as parse_script,
    push,
    push_value,
    sha256d,
)
from qsb2.tx import Input, Tx, parse_tx, varint  # noqa: E402

OP_NOT = 0x91
OP_2 = 0x52

DEFAULT_QSB_VERIFY = os.path.join(APP_DIR, "verifier", "target", "release", "qsb_verify")
DEFAULT_LEAN_BIN = os.path.join(REPO_ROOT, "pqsb-lean", ".lake", "build", "bin", "pqsb-script-check")
MAINNET_DIR = os.path.join(APP_DIR, "mainnet")

_HEX_RE = re.compile(r"\A[0-9a-fA-F]+\Z")
_EMITTED_HEX_RE = re.compile(rb"\A(?:[0-9a-f]{2})+\Z")


def require(condition, message):
    """An archive or control check that also holds under `python3 -O`, which strips `assert`."""
    if not condition:
        raise RuntimeError(message)


def parse_emitted_scripts(stdout, labels):
    """Decode emitter stdout: one newline-terminated line of lowercase hex byte pairs per label."""
    records = stdout.split(b"\n")
    if records.pop() != b"":
        raise RuntimeError("emitter output does not end with a newline")
    if len(records) != len(labels):
        raise RuntimeError(f"emitter line count mismatch: expected {len(labels)}, got {len(records)}")
    scripts = []
    for label, record in zip(labels, records):
        if not _EMITTED_HEX_RE.match(record):
            raise RuntimeError(f"malformed emitter output for {label}: {record[:60]!r}")
        scripts.append(bytes.fromhex(record.decode("ascii")))
    return scripts


def run_emitter(lean_bin, flag, lines, labels, timeout=60):
    """Run `pqsb-script-check <flag>` on the parameter lines and decode one script per label."""
    proc = subprocess.run(
        [lean_bin, flag],
        input=("\n".join(lines) + "\n").encode("ascii"),
        capture_output=True,
        timeout=timeout,
        shell=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"pqsb-script-check {flag} failed ({proc.returncode}): {proc.stderr.decode(errors='replace')}"
        )
    return parse_emitted_scripts(proc.stdout, labels)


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


def validate_spend_record(spk_hex, amount_sat, tx_hex, input_index):
    """Fail-closed validation of spend-record fields (rejects empty/whitespace/non-hex/negative)."""
    if not isinstance(spk_hex, str) or not spk_hex or len(spk_hex) % 2 != 0 or not _HEX_RE.match(spk_hex):
        raise ValueError(f"invalid scriptPubKey hex: {spk_hex!r}")
    if not isinstance(tx_hex, str) or not tx_hex or len(tx_hex) % 2 != 0 or not _HEX_RE.match(tx_hex):
        raise ValueError(f"invalid tx hex: {tx_hex!r}")
    if isinstance(amount_sat, bool) or not isinstance(amount_sat, int) or amount_sat < 0 or amount_sat >= (1 << 64):
        raise ValueError(f"invalid amount_sat: {amount_sat!r}")
    if isinstance(input_index, bool) or not isinstance(input_index, int) or input_index < 0:
        raise ValueError(f"invalid input_index: {input_index!r}")
    return f"{spk_hex} {amount_sat} {tx_hex} {input_index}"


def run_verifier_batch(bin_path, args, records, timeout=30):
    """Run a spend-record batch verifier fail-closed (shell=False, strict line count & '0'/'1' check)."""
    if not (os.path.isfile(bin_path) and os.access(bin_path, os.X_OK)):
        raise RuntimeError(f"verifier binary missing or not executable: {bin_path}")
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
        raise RuntimeError(
            f"{bin_path} line count mismatch: expected {len(records)}, got {len(out_lines)}"
        )
    results = []
    for i, tok in enumerate(out_lines):
        if tok not in ("0", "1"):
            name = records[i][0]
            raise RuntimeError(f"{bin_path} returned invalid token {tok!r} for vector {name!r}")
        results.append(tok == "1")
    return results


# ---------------------------------------------------------------------------
# Full 256-value Python sighash helper (for generating test vectors only;
# Lean computes sighash live inside pqsb-script-check).
# ---------------------------------------------------------------------------

def full_bip143_digest(tx, index, script_code, amount, hash_type):
    base_type = hash_type & 0x1f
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
        + struct.pack("<qI", amount, inp.sequence)
        + hash_outputs
        + struct.pack("<II", tx.locktime, hash_type)
    )
    return int.from_bytes(sha256d(pre), "big")


def full_legacy_digest(tx, index, script_code, hash_type):
    base_type = hash_type & 0x1f
    anyone_can_pay = (hash_type & 0x80) != 0
    if base_type == 3 and index >= len(tx.outputs):
        # Bitcoin Core uint256::ONE = 0x01 || 0x00*31 -> 1 << 248 big-endian
        return 1 << 248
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
            buf += struct.pack("<Q", 0xffffffffffffffff) + varint(0)
        v, spk = tx.outputs[index]
        buf += struct.pack("<q", v) + varint(len(spk)) + spk
    else:
        buf += varint(len(tx.outputs)) + tx.outputs_bytes()
    buf += struct.pack("<II", tx.locktime, hash_type)
    return int.from_bytes(sha256d(bytes(buf)), "big")


def make_p2wsh_spend(witness_script, witness_args, amount=100_000, n_inputs=1, n_outputs=1, input_index=0):
    tx = Tx(version=2, locktime=0)
    for k in range(n_inputs):
        tx.inputs.append(Input(f"{(k + 1):02x}" * 32, k, sequence=0xffffffff - k))
    for k in range(n_outputs):
        tx.outputs.append((1000 + k, b"\x51"))
    spk = b"\x00\x20" + hashlib.sha256(witness_script).digest()
    tx.inputs[input_index].witness = list(witness_args) + [witness_script]
    return spk, amount, tx


def make_legacy_spend(script_pub_key, script_sig, amount=100_000, n_inputs=1, n_outputs=1, input_index=0):
    tx = Tx(version=1, locktime=0)
    for k in range(n_inputs):
        ss = script_sig if k == input_index else b""
        tx.inputs.append(Input(f"{(k + 1):02x}" * 32, k, sequence=0xffffffff - k, script_sig=ss))
    for k in range(n_outputs):
        tx.outputs.append((1000 + k, b"\x51"))
    return script_pub_key, amount, tx


def build_vectors():
    """Returns list of (name, spk_hex, amount_sat, tx_hex, input_index, expected_bool, model_info_or_none)."""
    vectors = []

    def add(name, spk, amt, tx, idx, expected, model_info=None):
        vectors.append((name, spk.hex(), amt, tx.serialize().hex(), idx, expected, model_info))

    # 1. All 4 archived mainnet spend pairs
    for name in ("pins-88-1", "legacy-124-1", "p2wsh", "p2wsh-2"):
        with open(os.path.join(MAINNET_DIR, f"{name}-funding.hex")) as f:
            ftx = parse_tx(bytes.fromhex(f.read().strip()))
        with open(os.path.join(MAINNET_DIR, f"{name}-spend.hex")) as f:
            shex = f.read().strip()
        stx = parse_tx(bytes.fromhex(shex))
        vout = stx.inputs[0].vout
        amt, spk = ftx.outputs[vout]
        vectors.append((f"mainnet/{name}", spk.hex(), amt, shex, 0, True, None))
        # Also compare qsb2/model.py on mainnet spends
        if name == "legacy-124-1":
            # legacy-124-1 scriptSig is push-only, so we can pass its pushes to model.run
            from qsb2.script import parse as _parse, push_value as _pv
            stack_m = [_pv(o, it) for o, it in _parse(stx.inputs[0].script_sig)]
            vectors[-1] = (f"mainnet/{name}", spk.hex(), amt, shex, 0, True, (spk, stack_m, stx, 0, None, True))
        else:
            wit = stx.inputs[0].witness
            vectors[-1] = (f"mainnet/{name}", spk.hex(), amt, shex, 0, True, (wit[-1], wit[:-1], stx, 0, amt, False))

    # Deterministic keys:
    # sk_even = 1 -> G has even y
    sk_even = 1
    pt_even = ecc.mul(sk_even)
    require((pt_even[1] & 1) == 0, "sk_even must give an even y")
    pub_comp_even = ecc.compress(pt_even)
    pub_uncomp_even = b"\x04" + pt_even[0].to_bytes(32, "big") + pt_even[1].to_bytes(32, "big")
    pub_hybrid06_valid = b"\x06" + pt_even[0].to_bytes(32, "big") + pt_even[1].to_bytes(32, "big")
    pub_hybrid07_wrong = b"\x07" + pt_even[0].to_bytes(32, "big") + pt_even[1].to_bytes(32, "big")

    # sk_odd = ecc.N - 1 -> -G has odd y
    sk_odd = ecc.N - 1
    pt_odd = ecc.mul(sk_odd)
    require((pt_odd[1] & 1) == 1, "sk_odd must give an odd y")
    pub_hybrid07_valid = b"\x07" + pt_odd[0].to_bytes(32, "big") + pt_odd[1].to_bytes(32, "big")
    pub_hybrid06_wrong = b"\x06" + pt_odd[0].to_bytes(32, "big") + pt_odd[1].to_bytes(32, "big")

    # 2. Hybrid 0x06/0x07 keys (SegWit + Legacy, valid & wrong parity)
    for label, pub, sk, expected in [
        ("hybrid06_even_valid", pub_hybrid06_valid, sk_even, True),
        ("hybrid07_even_wrong", pub_hybrid07_wrong, sk_even, False),
        ("hybrid07_odd_valid", pub_hybrid07_valid, sk_odd, True),
        ("hybrid06_odd_wrong", pub_hybrid06_wrong, sk_odd, False),
    ]:
        ws = push(pub) + bytes([OP_CHECKSIG])
        spk, amt, tx = make_p2wsh_spend(ws, [b""])
        z = full_bip143_digest(tx, 0, ws, amt, 0x01)
        r, s = ecc.sign(sk, z)
        tx.inputs[0].witness[0] = ecc.der(r, s, 0x01)
        add(f"segwit/{label}", spk, amt, tx, 0, expected)

        spk_l = push(pub) + bytes([OP_CHECKSIG])
        _, amt_l, tx_l = make_legacy_spend(spk_l, b"")
        z_l = full_legacy_digest(tx_l, 0, spk_l, 0x01)
        r_l, s_l = ecc.sign(sk, z_l)
        tx_l.inputs[0].script_sig = push(ecc.der(r_l, s_l, 0x01))
        add(f"legacy/{label}", spk_l, amt_l, tx_l, 0, expected)

    # 3. High-S signatures (N - s) in SegWit and Legacy (and modeled subset check for low-S)
    ws_comp = push(pub_comp_even) + bytes([OP_CHECKSIG])
    spk, amt, tx = make_p2wsh_spend(ws_comp, [b""])
    z = full_bip143_digest(tx, 0, ws_comp, amt, 0x01)
    r, s = ecc.sign(sk_even, z)
    tx.inputs[0].witness[0] = ecc.der(r, ecc.N - s, 0x01)
    add("segwit/high_s", spk, amt, tx, 0, True, (ws_comp, [tx.inputs[0].witness[0]], tx, 0, amt, False))

    _, amt_l, tx_l = make_legacy_spend(ws_comp, b"")
    z_l = full_legacy_digest(tx_l, 0, ws_comp, 0x01)
    r_l, s_l = ecc.sign(sk_even, z_l)
    tx_l.inputs[0].script_sig = push(ecc.der(r_l, ecc.N - s_l, 0x01))
    add("legacy/high_s", ws_comp, amt_l, tx_l, 0, True, (ws_comp, [ecc.der(r_l, ecc.N - s_l, 0x01)], tx_l, 0, None, True))

    # 4. Non-SIGHASH_ALL types (0x00, 0x02, 0x03, 0x7f, 0x81, 0x82, 0x83) + Legacy SIGHASH_SINGLE bug
    for ht in (0x00, 0x02, 0x03, 0x7f, 0x81, 0x82, 0x83):
        spk, amt, tx = make_p2wsh_spend(ws_comp, [b""], n_inputs=2, n_outputs=2, input_index=1)
        z = full_bip143_digest(tx, 1, ws_comp, amt, ht)
        r, s = ecc.sign(sk_even, z)
        tx.inputs[1].witness[0] = ecc.der(r, s, ht)
        add(f"segwit/sighash_0x{ht:02x}", spk, amt, tx, 1, True)

        _, amt_l, tx_l = make_legacy_spend(ws_comp, b"", n_inputs=2, n_outputs=2, input_index=1)
        z_l = full_legacy_digest(tx_l, 1, ws_comp, ht)
        r_l, s_l = ecc.sign(sk_even, z_l)
        tx_l.inputs[1].script_sig = push(ecc.der(r_l, s_l, ht))
        add(f"legacy/sighash_0x{ht:02x}", ws_comp, amt_l, tx_l, 1, True)

    # Legacy SIGHASH_SINGLE bug: input_index=1 >= len(outputs)=1 -> uint256::ONE = 1 << 248
    for ht in (0x03, 0x83):
        _, amt_b, tx_b = make_legacy_spend(ws_comp, b"", n_inputs=2, n_outputs=1, input_index=1)
        z_bug = 1 << 248
        r_b, s_b = ecc.sign(sk_even, z_bug)
        tx_b.inputs[1].script_sig = push(ecc.der(r_b, s_b, ht))
        add(f"legacy/sighash_single_bug_valid_0x{ht:02x}", ws_comp, amt_b, tx_b, 1, True)

        # Signing a wrong digest (e.g. 0) must fail
        r_w, s_w = ecc.sign(sk_even, 42)
        _, amt_w, tx_w = make_legacy_spend(ws_comp, push(ecc.der(r_w, s_w, ht)), n_inputs=2, n_outputs=1, input_index=1)
        add(f"legacy/sighash_single_bug_wrong_0x{ht:02x}", ws_comp, amt_w, tx_w, 1, False)

    # 5. CScriptNum 5-byte overflow, 5-byte negative-zero, non-minimal <=4B
    # OP_ADD(0x7fffffff, 1) -> 5-byte 0x0000008000 -> castToBool true
    max_i32 = b"\xff\xff\xff\x7f"
    ws_add_bool = push(max_i32) + bytes([OP_1, OP_ADD])
    spk, amt, tx = make_p2wsh_spend(ws_add_bool, [])
    add("segwit/cscriptnum_5b_add_bool_true", spk, amt, tx, 0, True)

    # OP_ADD(0x7fffffff, 1) fed to OP_PICK -> fails decodeNum (5 bytes > 4)
    ws_add_pick = bytes([OP_1]) + push(max_i32) + bytes([OP_1, OP_ADD, OP_PICK])
    spk, amt, tx = make_p2wsh_spend(ws_add_pick, [])
    add("segwit/cscriptnum_5b_pick_fail", spk, amt, tx, 0, False)

    # OP_ADD(0x7fffffff, 1) fed to OP_MIN -> fails decodeNum
    ws_add_min = push(max_i32) + bytes([OP_1, OP_ADD, OP_1, OP_MIN])
    spk, amt, tx = make_p2wsh_spend(ws_add_min, [])
    add("segwit/cscriptnum_5b_min_fail", spk, amt, tx, 0, False)

    # 5-byte negative zero 0x0000000080 -> castToBool false (tested via OP_IF, since OP_NOT uses CScriptNum <=4B)
    neg_zero_5b = b"\x00\x00\x00\x00\x80"
    spk, amt, tx = make_p2wsh_spend(push(neg_zero_5b), [])
    add("segwit/cscriptnum_5b_neg_zero_false", spk, amt, tx, 0, False, (push(neg_zero_5b), [], tx, 0, amt, False))

    OP_IF, OP_ELSE, OP_ENDIF = 0x63, 0x67, 0x68
    spk, amt, tx = make_p2wsh_spend(push(neg_zero_5b) + bytes([OP_IF, OP_0, OP_ELSE, OP_1, OP_ENDIF]), [])
    add("segwit/cscriptnum_5b_neg_zero_if_false", spk, amt, tx, 0, True)

    # 5-byte 0x0100000000 -> castToBool true
    nz_5b = b"\x01\x00\x00\x00\x00"
    spk, amt, tx = make_p2wsh_spend(push(nz_5b), [])
    add("segwit/cscriptnum_5b_nonzero_true", spk, amt, tx, 0, True, (push(nz_5b), [], tx, 0, amt, False))

    # Non-minimal <=4B numbers: 0x00, 0x80, 0x0100
    for nm_name, nm_bytes in [("00", b"\x00"), ("80", b"\x80"), ("0100", b"\x01\x00")]:
        ws_nm = push(nm_bytes) + bytes([OP_1, OP_ADD])
        spk, amt, tx = make_p2wsh_spend(ws_nm, [])
        add(f"segwit/nonminimal_{nm_name}_add", spk, amt, tx, 0, True, (ws_nm, [], tx, 0, amt, False))

    # 6. NULLFAIL off: bad strict-DER -> false (OP_NOT passes); non-strict DER -> abort (OP_NOT fails)
    bad_strict_sig = ecc.der(1, 1, 0x01)
    ws_not = push(pub_comp_even) + bytes([OP_CHECKSIG, OP_NOT])
    spk, amt, tx = make_p2wsh_spend(ws_not, [bad_strict_sig])
    add("segwit/nullfail_off_bad_strict_der_not", spk, amt, tx, 0, True)

    # Non-strict DER (extra leading 0x00 on r) -> must abort even with OP_NOT
    non_strict_sig = b"\x30\x07\x02\x02\x00\x01\x02\x01\x01\x01"
    spk, amt, tx = make_p2wsh_spend(ws_not, [non_strict_sig])
    add("segwit/dersion_nonstrict_aborts_even_with_not", spk, amt, tx, 0, False)

    # Empty sig + OP_CHECKSIG OP_NOT -> True
    spk, amt, tx = make_p2wsh_spend(ws_not, [b""])
    add("segwit/empty_sig_checksig_not", spk, amt, tx, 0, True)

    # 0x30-prefix pubkey & 20-byte hash pubkey + strict DER sig + OP_CHECKSIG OP_NOT -> True
    ws_30 = push(b"\x30" + b"\x01" * 32) + bytes([OP_CHECKSIG, OP_NOT])
    spk, amt, tx = make_p2wsh_spend(ws_30, [bad_strict_sig])
    add("segwit/bad_pub_0x30_checksig_not", spk, amt, tx, 0, True)

    ws_20 = push(b"\x11" * 20) + bytes([OP_CHECKSIG, OP_NOT])
    spk, amt, tx = make_p2wsh_spend(ws_20, [bad_strict_sig])
    add("segwit/bad_pub_20b_checksig_not", spk, amt, tx, 0, True)

    # 7. OP_CHECKMULTISIGVERIFY NULLDUMMY & Legacy FindAndDelete
    ws_msig = bytes([OP_1]) + push(pub_comp_even) + bytes([OP_1, OP_CHECKMULTISIGVERIFY, OP_1])
    spk, amt, tx = make_p2wsh_spend(ws_msig, [b"\x01", b""])
    z = full_bip143_digest(tx, 0, ws_msig, amt, 0x01)
    r, s = ecc.sign(sk_even, z)
    tx.inputs[0].witness[1] = ecc.der(r, s, 0x01)
    # Non-empty dummy 0x01 -> must fail NULLDUMMY
    add("segwit/multisig_nulldummy_fail", spk, amt, tx, 0, False, (ws_msig, tx.inputs[0].witness[:-1], tx, 0, amt, False))

    # Empty dummy b"" -> must pass
    tx.inputs[0].witness[0] = b""
    add("segwit/multisig_nulldummy_pass", spk, amt, tx, 0, True, (ws_msig, list(tx.inputs[0].witness[:-1]), tx, 0, amt, False))

    # Legacy FindAndDelete: <push(sig)> OP_DROP is a stack no-op during execution,
    # while FindAndDelete strips <push(sig)> from scriptCode leaving OP_DROP <pub> OP_CHECKSIG.
    _, amt_fd, tx_fd = make_legacy_spend(b"", b"")
    spk_without = bytes([OP_DROP]) + push(pub_comp_even) + bytes([OP_CHECKSIG])
    z_fd = full_legacy_digest(tx_fd, 0, spk_without, 0x01)
    r_fd, s_fd = ecc.sign(sk_even, z_fd)
    sig_fd = ecc.der(r_fd, s_fd, 0x01)
    spk_with = push(sig_fd) + spk_without
    tx_fd.inputs[0].script_sig = push(sig_fd)
    add("legacy/find_and_delete_sig", spk_with, amt_fd, tx_fd, 0, True, (spk_with, [sig_fd], tx_fd, 0, None, True))

    # Legacy OP_CHECKMULTISIG with empty sig b"" + OP_NOT -> returns True (does not abort)
    spk_msig_empty = bytes([OP_0, OP_0, OP_1]) + push(pub_comp_even) + bytes([OP_1, OP_CHECKMULTISIG, OP_NOT])
    _, amt_me, tx_me = make_legacy_spend(spk_msig_empty, b"")
    add("legacy/multisig_empty_sig_not", spk_msig_empty, amt_me, tx_me, 0, True)

    # 8. Bare-Legacy non-push-only scriptSig (OP_1 OP_DUP, scriptPubKey = OP_DROP)
    spk_np = bytes([OP_DROP])
    ss_np = bytes([OP_1, OP_DUP])
    _, amt_np, tx_np = make_legacy_spend(spk_np, ss_np)
    add("legacy/non_pushonly_scriptsig", spk_np, amt_np, tx_np, 0, True)

    return vectors


def check_scoped_model(vectors):
    """Compare qsb2/model.py ONLY on vectors explicitly tagged with `model_info` (modeled subset)."""
    checked = 0
    for name, _, _, _, _, expected, model_info in vectors:
        if model_info is None:
            continue
        script, stack, tx, idx, amount, is_legacy = model_info
        ok, reason, _ = model.run(script, stack, tx, idx, amount=amount, legacy=is_legacy)
        if ok != expected:
            raise AssertionError(
                f"qsb2/model.py mismatch on {name}: expected {expected}, got {ok} ({reason})"
            )
        checked += 1
    return checked


def test_fail_closed_harness():
    """Verify our harness fails closed on missing binary, '?' output, and malformed inputs."""
    # 1. Missing binary -> RuntimeError
    try:
        run_verifier_batch("/nonexistent/path/qsb_verify_missing", [], [("t", "51", 1, "01" * 10, 0)])
        raise AssertionError("expected RuntimeError for missing binary")
    except RuntimeError:
        pass

    # 2. Malformed spend-record tokens -> ValueError
    for bad in [
        ("", 1, "00", 0),
        ("51\n", 1, "00", 0),
        ("515\n", 1, "00", 0),
        ("51", 1, "000\n", 0),
        ("5", 1, "00", 0),
        ("zz", 1, "00", 0),
        ("51", -1, "00", 0),
        ("51", True, "00", 0),
        ("51", 1, "00", -1),
    ]:
        try:
            validate_spend_record(*bad)
            raise AssertionError(f"expected ValueError for malformed record {bad!r}")
        except ValueError:
            pass

    # 3. '?' output from binary -> RuntimeError
    with tempfile.TemporaryDirectory() as tmpdir:
        fake_bin = os.path.join(tmpdir, "fake_q")
        with open(fake_bin, "w") as f:
            f.write("#!/bin/sh\necho '?'\n")
        os.chmod(fake_bin, 0o755)
        try:
            run_verifier_batch(fake_bin, [], [("t", "51", 1, "00", 0)])
            raise AssertionError("expected RuntimeError on '?' output")
        except RuntimeError:
            pass


def _expect_raises(expected, call, what):
    try:
        call()
    except expected:
        return
    raise AssertionError(f"expected {expected.__name__} for {what}")


def test_emit_fail_closed():
    """Emitter output outside the strict hex protocol, and well-formed output with the wrong bytes, fail."""
    labels = ["a", "b"]
    if parse_emitted_scripts(b"00ff\n51\n", labels) != [b"\x00\xff", b"\x51"]:
        raise AssertionError("parse_emitted_scripts rejected or misread well-formed output")
    for bad in [
        b"00 ff\n51\n",
        b"00ff \n51\n",
        b" 00ff\n51\n",
        b"00\tff\n51\n",
        b"00ff\r\n51\r\n",
        b"00f\n51\n",
        b"00FF\n51\n",
        b"00fg\n51\n",
        b"\n51\n",
        b"00ff\n51",
        b"00ff\n",
        b"00ff\n51\n51\n",
        b"00ff\n51\n\n",
        b"00ff\n51\nerror: bad input\n",
        b"",
    ]:
        _expect_raises(RuntimeError, lambda: parse_emitted_scripts(bad, labels), f"emitter output {bad!r}")

    _expect_raises(RuntimeError, lambda: require(False, "control"), "a failed control check")

    with tempfile.TemporaryDirectory() as tmpdir:
        def fake_emitter(name, per_line):
            path = os.path.join(tmpdir, name)
            with open(path, "w") as f:
                f.write(f"#!/bin/sh\nwhile read -r line; do echo '{per_line}'; done\n")
            os.chmod(path, 0o755)
            return path

        spaced = fake_emitter("spaced", "00 51")
        wrong = fake_emitter("wrong", "0051")
        for check in (check_emit_segwit, check_emit_legacy):
            _expect_raises(RuntimeError, lambda: check(spaced), f"{check.__name__} on spaced hex")
            _expect_raises(AssertionError, lambda: check(wrong), f"{check.__name__} on wrong script bytes")


def check_emit_segwit(lean_bin):
    """Verify PQSB.Script.segwitPinScript == qsb2/p2wsh_pins.py:script_of byte-for-byte."""
    cases = []
    pub = b"\x02" + b"\x11" * 32

    # 1. All p2wsh_pins.LEVELS (64, 72, 80, 87, 88, 95)
    for lvl, (limits, n_coms, p_pins) in sorted(p2wsh_pins.LEVELS.items()):
        coms = [hashlib.sha256(f"com-{lvl}-{j}".encode()).digest()[:20] for j in range(n_coms)]
        cases.append((f"LEVELS[{lvl}] ({n_coms},{len(limits)},{p_pins})", coms, pub, list(limits), p_pins, None))

    # 2. Direct (110, 8, 4) (PinsLevel91.lean)
    limits_91 = [55] + [59] * 7
    coms_91 = [hashlib.sha256(f"com-91-{j}".encode()).digest()[:20] for j in range(110)]
    cases.append(("PinsLevel91 (110,8,4)", coms_91, pub, limits_91, 4, None))

    # 3. 96-bit (79, 9, 4) (PinsParams.lean)
    limits_96 = [54] + [59] * 8
    coms_96 = [hashlib.sha256(f"com-96-{j}".encode()).digest()[:20] for j in range(79)]
    cases.append(("PinsParams96 (79,9,4)", coms_96, pub, limits_96, 4, None))

    # 4. Archived mainnet/pins-88-1 (N=79, h=9, p=4, limits=(55,59*8))
    with open(os.path.join(MAINNET_DIR, "pins-88-1-spend.hex")) as f:
        stx = parse_tx(bytes.fromhex(f.read().strip()))
    wit_script = stx.inputs[0].witness[-1]
    items = [(o, push_value(o, it)) for o, it in parse_script(wit_script)]
    # First 79 pushes are C_79 .. C_1 in reverse order; last push before OP_CHECKSIG is pub
    coms_rev = [pv for (_, pv) in items[:79]]
    require(len(coms_rev) == 79 and all(c is not None and len(c) == 20 for c in coms_rev),
            "mainnet/pins-88-1: expected 79 commitments of 20 bytes")
    coms_mainnet = list(reversed(coms_rev))
    pub_mainnet = items[-2][1]
    require(pub_mainnet is not None and len(pub_mainnet) == 33, "mainnet/pins-88-1: expected a 33-byte key")
    limits_88, n_88, p_88 = p2wsh_pins.LEVELS[88]
    require(n_88 == 79, "LEVELS[88] must have 79 commitments")
    cases.append(("mainnet/pins-88-1", coms_mainnet, pub_mainnet, list(limits_88), p_88, wit_script))

    # 5. Edge pin counts: p = 0 and p = h
    coms_edge = [hashlib.sha256(f"com-edge-{j}".encode()).digest()[:20] for j in range(10)]
    cases.append(("edge-p0 (10,4,0)", coms_edge, pub, [55, 59, 59, 59], 0, None))
    cases.append(("edge-ph (10,4,4)", coms_edge, pub, [55, 59, 59, 59], 4, None))

    lines = []
    for _, coms, pk, lims, p_pins, _ in cases:
        coms_str = ",".join(c.hex() for c in coms)
        lims_str = ",".join(str(x) for x in lims)
        lines.append(f"{len(coms)} {len(lims)} {p_pins} {pk.hex()} {coms_str} {lims_str}")

    scripts = run_emitter(lean_bin, "--emit-segwit", lines, [case[0] for case in cases])

    for (label, coms, pk, lims, p_pins, expected_raw), lean_bytes in zip(cases, scripts):
        py_bytes = p2wsh_pins.script_of(coms, pk, lims, p_pins)
        if lean_bytes != py_bytes:
            raise AssertionError(f"segwitPinScript != script_of for {label}")
        if expected_raw is not None and lean_bytes != expected_raw:
            raise AssertionError(f"segwitPinScript != mainnet witnessScript for {label}")
    return len(cases)


def _bare_legacy_lock(D, t, pub, scoms, coms):
    """A legacy_four.Lock over given commitments, built without its secrets: `_layout` reads only these fields."""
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


def _mainnet_legacy_lock():
    """The lock of mainnet/legacy-124-1, with every literal read back from its funding scriptPubKey."""
    with open(os.path.join(MAINNET_DIR, "legacy-124-1-funding.hex")) as f:
        ftx = parse_tx(bytes.fromhex(f.read().strip()))
    with open(os.path.join(MAINNET_DIR, "legacy-124-1-spend.hex")) as f:
        stx = parse_tx(bytes.fromhex(f.read().strip()))
    script = ftx.outputs[stx.inputs[0].vout][1]
    D, t, K, Ns = legacy_four.LEVELS[124]
    pushes = [pv for o, pv in ((o, push_value(o, it)) for o, it in parse_script(script))
              if pv is not None and 0x01 <= o <= 0x4b and len(pv) in (9, 20, 33)]
    pub, rest = pushes[0], pushes[1:]
    require(len(pub) == 33 and len(rest) == sum(Ns) + 2 * K, "mainnet/legacy-124-1: unexpected push layout")
    scoms = [None] * 4
    at = 0
    for i in (0, 3, 2, 1):
        scoms[i] = list(reversed(rest[at:at + Ns[i]])); at += Ns[i]
    pairs = rest[at:]
    dummies = list(reversed(pairs[0::2])); coms = list(reversed(pairs[1::2]))
    require(all(len(c) == 20 for v in scoms for c in v) and all(len(c) == 20 for c in coms),
            "mainnet/legacy-124-1: commitments must have 20 bytes")
    require(dummies == legacy.dummy_signatures(K), "mainnet/legacy-124-1: unexpected dummy signatures")
    return _bare_legacy_lock(D, t, pub, scoms, coms), script


def check_emit_legacy(lean_bin):
    """Verify PQSB.Script.legacyFourScript == qsb2/legacy_four.py:Lock._layout byte-for-byte."""
    pub = b"\x02" + b"\x11" * 32
    cases = []

    def fresh(label, D, t, K, Ns):
        scoms = [[hashlib.sha256(f"scom-{label}-{i}-{j}".encode()).digest()[:20] for j in range(n)]
                 for i, n in enumerate(Ns)]
        coms = [hashlib.sha256(f"com-{label}-{e}".encode()).digest()[:20] for e in range(K)]
        cases.append((label, _bare_legacy_lock(D, t, pub, scoms, coms), None))

    # 1. All legacy_four.LEVELS (92, 100, 108, 116, 124, 132, 140)
    for lvl, (D, t, K, Ns) in sorted(legacy_four.LEVELS.items()):
        fresh(f"LEVELS[{lvl}]", D, t, K, Ns)

    # 2. Paper-only parameterizations (PQSB/Resources.lean legacy_script_sizes, Appendix E)
    fresh("paper-132-alt K=220", (56, 56, 56, 55), (3, 4, 5), 220, (30, 30, 20, 50))
    fresh("paper-124 K=157", (56, 56, 56, 56), (4, 4, 4), 157, (18, 20, 21, 21))
    fresh("paper-124 K=110", (56, 56, 56, 56), (4, 4, 4), 110, (13, 13, 14, 14))

    # 3. Archived mainnet/legacy-124-1
    lock, raw = _mainnet_legacy_lock()
    cases.append(("mainnet/legacy-124-1", lock, raw))

    # 4. Small shapes: the smallest lists, and unequal t
    fresh("edge-min", (9, 9, 9, 9), (1, 1, 1), 3, (1, 1, 1, 1))
    fresh("edge-toy", (9, 9, 9, 9), (1, 1, 1), 4, (2, 2, 2, 2))
    fresh("edge-t", (56, 55, 57, 56), (2, 1, 3), 9, (3, 1, 2, 4))

    lines = []
    for _, lock, _ in cases:
        fields = [",".join(str(x) for x in lock.D), ",".join(str(x) for x in lock.t), str(lock.K),
                  ",".join(str(x) for x in lock.Ns), lock.pub.hex(),
                  ",".join(c.hex() for v in lock.scoms for c in v),
                  ",".join(c.hex() for c in lock.coms), ",".join(j.hex() for j in lock.J)]
        lines.append(" ".join(fields))

    scripts = run_emitter(lean_bin, "--emit-legacy", lines, [case[0] for case in cases])

    for (label, lock, expected_raw), lean_bytes in zip(cases, scripts):
        if lean_bytes != lock.script:
            raise AssertionError(f"legacyFourScript != Lock._layout for {label}")
        if expected_raw is not None and lean_bytes != expected_raw:
            raise AssertionError(f"legacyFourScript != mainnet scriptPubKey for {label}")
    return len(cases)


def main():
    ap = argparse.ArgumentParser(description="Fail-closed PQSB Lean 4 Script conformance harness")
    ap.add_argument("--verify-vectors-only", action="store_true",
                    help="Validate all vectors against qsb_verify + pqsb-script-check --self-test (pre-Core merge)")
    ap.add_argument("--qsb-verify", default=None, help="Path to qsb_verify")
    ap.add_argument("--lean-bin", default=None, help="Path to pqsb-script-check")
    args = ap.parse_args()

    qsb_verify = resolve_qsb_verify(args.qsb_verify)
    lean_bin = resolve_lean_bin(args.lean_bin)

    test_fail_closed_harness()
    test_emit_fail_closed()
    print("[ok] fail-closed harness unit tests passed")

    # Always run pqsb-script-check --self-test
    proc = subprocess.run([lean_bin, "--self-test"], capture_output=True, text=True, timeout=60, shell=False)
    if proc.returncode != 0:
        raise RuntimeError(f"pqsb-script-check --self-test failed ({proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
    print(f"[ok] {proc.stdout.strip()}")

    vectors = build_vectors()
    oracle_res = run_verifier_batch(qsb_verify, [], [(v[0], v[1], v[2], v[3], v[4]) for v in vectors])
    for v, got in zip(vectors, oracle_res):
        if got != v[5]:
            raise AssertionError(f"Oracle mismatch on {v[0]}: expected {v[5]}, qsb_verify returned {got}")
    print(f"[ok] qsb_verify matched all {len(vectors)} test vectors")

    model_checked = check_scoped_model(vectors)
    print(f"[ok] qsb2/model.py matched all {model_checked} scoped-subset vectors")

    if args.verify_vectors_only:
        print("lean_conformance.py --verify-vectors-only: ALL PASSED")
        return 0

    # Full differential mode (post-Core merge)
    emit_count = check_emit_segwit(lean_bin)
    print(f"[ok] segwitPinScript == qsb2/p2wsh_pins.py:script_of byte-for-byte on all {emit_count} lock configs")

    legacy_count = check_emit_legacy(lean_bin)
    print(f"[ok] legacyFourScript == qsb2/legacy_four.py:Lock._layout byte-for-byte on all {legacy_count} lock configs")

    lean_res = run_verifier_batch(lean_bin, ["--batch"], [(v[0], v[1], v[2], v[3], v[4]) for v in vectors])
    mismatches = []
    for v, o_got, l_got in zip(vectors, oracle_res, lean_res):
        if o_got != l_got:
            mismatches.append((v[0], o_got, l_got))
    if mismatches:
        details = "\n".join(f"  {n}: qsb_verify={o}, lean={l}" for n, o, l in mismatches)
        raise AssertionError(f"Differential mismatches ({len(mismatches)}/{len(vectors)}):\n{details}")
    print(f"[ok] pqsb-script-check --batch matched qsb_verify on all {len(vectors)} vectors")
    print("lean_conformance.py: ALL PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
