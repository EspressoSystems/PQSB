//! Many script checks through Bitcoin Core's consensus library, one per line.
//!
//! Reads lines `<scriptPubKey hex> <amount in satoshi> <spending transaction hex> <input index>` from standard
//! input and prints `1` or `0` for each, or `?` for a line that does not parse: whether that input passes script
//! verification with every consensus flag before Taproot (P2SH, DERSIG, NULLDUMMY, CHECKLOCKTIMEVERIFY,
//! CHECKSEQUENCEVERIFY, WITNESS). No relay rule is applied. `qsb2/check.py` runs it.
use bitcoinconsensus::{verify_with_flags, VERIFY_ALL_PRE_TAPROOT};
use std::io::{self, BufRead, Write};

fn main() {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = stdout.lock();
    for line in stdin.lock().lines() {
        let line = line.expect("read");
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() != 4 {
            writeln!(out, "?").unwrap();
            out.flush().unwrap();
            continue;
        }
        // A field that does not parse gets `?`, as a line of the wrong shape does: one bad line must not end the
        // process, which would leave the caller without answers for the lines after it.
        let fields = (
            hex::decode(parts[0]).ok(),
            parts[1].parse::<u64>().ok(),
            hex::decode(parts[2]).ok(),
            parts[3].parse::<usize>().ok(),
        );
        let (spk, amount, tx, index) = match fields {
            (Some(spk), Some(amount), Some(tx), Some(index)) => (spk, amount, tx, index),
            _ => {
                writeln!(out, "?").unwrap();
                out.flush().unwrap();
                continue;
            }
        };
        let ok = verify_with_flags(&spk, amount, &tx, None, index, VERIFY_ALL_PRE_TAPROOT).is_ok();
        writeln!(out, "{}", if ok { 1 } else { 0 }).unwrap();
        out.flush().unwrap();
    }
}
