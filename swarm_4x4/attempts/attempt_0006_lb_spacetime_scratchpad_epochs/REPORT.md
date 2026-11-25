RESULT: Proved unconditional `∀ p : Program, ValidMatmul4x4 p → p.cost ≥ 302` (`bestLBScore := 302`, closing the `[LB, UB]` gap to `365` against `UB = 667`) in pure Lean 4 (`Proofs/{Pigeonhole,TierDecomp,Algebra,SpaceTime}.lean` + `LowerBound.lean`).
CHANGE:
- `TierDecomp.lean`: Proved the exact Abel square-tier decomposition `p.cost ≥ ∑_{S ∈ {0,1,4,9,16,25}} (opsReadsAbove S p + exitReadsAbove S p)`.
- `Pigeonhole.lean` & `Algebra.lean`: Proved finite pigeonhole (`inj_le`, `surj_le`), `XorMod` pivot dimension bound (`pivots_le_length`), canonical-order-free `F_2` exterior homomorphism on `Spec.Poly` (`polyMulChecked` forces pure degree-1 operands when quadratic output is nonzero), `exitReadsAbove` sum `≥ 50` (`16+15+12+7`), `imDim ≥ 8` on all nonzero output combinations, and `F_{16}` companion-field Plotkin double-counting (`wedges.length ≥ 30`).
- `SpaceTime.lean` & `LowerBound.lean`: Partitioned instruction operand reads disjointly into `isQZero`, `isLowQ` (`1 ≤ imDim ≤ 2`), and `isHighQ` (`imDim ≥ 3`), proving:
  1. Multi-tier scratchpad span (`S ∈ {1,4,9,16,25}`): `traceCount isQZero S ≥ 32 - S` (`31 + 28 + 23 + 16 + 7 = 105`).
  2. Backward `qLive` essential `.mul`s + `lowPot` potential (`S = 0`): `traceCount isQZero 0 ≥ 60` and `traceCount isLowQ 0 ≥ 30`.
  3. Forward `H_3` creation hierarchy (`S = 0, 1`): `traceCount isHighQ 0 ≥ 32` and `traceCount isQNonZero 1 ≥ 25`.
  Total: `(60+30+32+16) + (31+25+15) + (28+12) + (23+7) + 16 + 7 = 302`.
CHECKS: Verified `lake build Matmul4x4` and `CheckGate.lean` (`GATE_JSON: {"lb": 302, "ub": 667, "gap": 365, "ub_axioms": "[propext, Classical.choice, Quot.sound]", "lb_axioms": "[propext, Classical.choice, Quot.sound]", "axioms_ok": true}`), with zero `sorry`, zero custom `axiom`, and zero `native_decide`.
DID NOT WORK: Bounding `CompReadsAbove 4` in isolation failed because `CompReadsAbove 4 = 0` is achievable if a circuit re-reads inputs 124 times at `> 4`; naive `E`-epoch wedge-sum `∑ Λ²(U_e)` without tracking quadratic live state `W_e` gave only `E ≥ 7` at `S = 4`.
RISKS: None; pure Lean 4 kernel proof using only `{propext, Classical.choice, Quot.sound}` against locked `Spec.lean` and `CheckGate.lean`.
NEXT LEVER: Combine last-write output cut-sets at `S = 4, 9` (`fCap(5) ≥ 20` on `opsReadsAbove 4`) with `addr 1` linear-refill intervals between essential `.mul`s (`S = 1`) and `imDim`-tier refinement on `B_{34}` to push `bestLBScore` from `302` toward `340–380+`.
