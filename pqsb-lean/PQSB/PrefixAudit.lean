/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Axiom report for the results about the prefix. This file is not imported by `PQSB.lean`; run it
with `lake build PQSB.PrefixAudit`. Every result depends on at most `propext`,
`Classical.choice` and `Quot.sound`.
-/
module

public import PQSB

open PQSB.Prefix

#print axioms decode_encode
#print axioms decode_canonical
#print axioms encoding_boundaries
#print axioms fixed_address
#print axioms pinned_run
#print axioms unpinned_run
#print axioms cleanup_run
#print axioms blocks_run
#print axioms prefix_run
#print axioms PQSB.poolRunStrict_eq
#print axioms PQSB.picks_eq_strict
#print axioms schedule_poolRunStrict
#print axioms schedule_picks
#print axioms positional_nodup
#print axioms parse_serialize
#print axioms byte_prefix_correspondence
#print axioms byte_prefix_success_iff
#print axioms step_height
#print axioms successful_peak
#print axioms prefix_peak
#print axioms prefix_counts
#print axioms prefix_bytes
#print axioms blocks_bytes
#print axioms framed_success
#print axioms duplicate_bytes_distinct_positions
#print axioms numeric_rejections
#print axioms script_limit_control
#print axioms Certificates.emitter_79_9_4
#print axioms Certificates.emitter_88_8_6
#print axioms Certificates.emitter_110_8_4
