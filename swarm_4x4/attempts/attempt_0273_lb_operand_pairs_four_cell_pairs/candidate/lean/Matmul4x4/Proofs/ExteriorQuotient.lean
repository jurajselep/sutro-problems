import Matmul4x4.Proofs.ExactProducts

namespace Matmul4x4.Proofs.ExteriorQuotient

open Matmul4x4.Spec Pigeonhole Algebra FourUse

private theorem strip_kept {V : Type} (M : XorMod V) (eval : Nat → V → Bool)
    (hadd : ∀ j x y, eval j (M.add x y) = bxor (eval j x) (eval j y))
    (k : Nat) (kept other : List V)
    (hkill : ∀ q ∈ kept, ∀ j < k, eval j q = false)
    (mask : Nat) (hmask : mask < pow2 (kept ++ other).length) :
    ∃ n < pow2 other.length,
      encodeBits eval k (comb M (kept ++ other) mask) =
        encodeBits eval k (comb M other n) := by
  induction kept generalizing mask with
  | nil => exact ⟨mask, hmask, rfl⟩
  | cons q kept ih =>
    have hhalf : mask / 2 < pow2 (kept ++ other).length := by
      simp only [List.cons_append, List.length_cons, pow2_succ] at hmask
      omega
    obtain ⟨n, hn, he⟩ :=
      ih (fun v hv => hkill v (List.Mem.tail _ hv)) (mask / 2) hhalf
    refine ⟨n, hn, ?_⟩
    simp only [List.cons_append, comb]
    split
    · rw [encodeBits_add_zero_on M k eval _ _ hadd (hkill q (List.Mem.head _))]
      exact he
    · exact he

/-- Independent quotient directions, represented by dual pivots annihilating
every kept option, must be paid for by distinct remaining generator slots. -/
theorem budget {V : Type} (M : XorMod V) (kept other targets : List V)
    (eval : Nat → V → Bool)
    (hz : ∀ j, eval j M.zero = false)
    (hadd : ∀ j x y, eval j (M.add x y) = bxor (eval j x) (eval j y))
    (hkill : ∀ q ∈ kept, ∀ j < targets.length, eval j q = false)
    (hpiv : ∀ i j, i < targets.length → j < targets.length →
      eval j (nthDef M.zero targets i) = (i == j))
    (hspan : ∀ q ∈ targets, InSpan M (kept ++ other) q) :
    targets.length ≤ other.length := by
  apply le_of_pow2_le
  apply surj_le (pow2 other.length) (pow2 targets.length)
    (fun n => encodeBits eval targets.length (comb M other n))
  intro y hy
  obtain ⟨mask, hmask, hcomb⟩ :=
    inSpan_mono M targets hspan (show InSpan M targets (comb M targets y) from ⟨y, hy, rfl⟩)
  obtain ⟨n, hn, he⟩ := strip_kept M eval hadd targets.length kept other hkill mask hmask
  refine ⟨n, hn, ?_⟩
  rw [← he, hcomb]
  exact encodeBits_comb_pivots M targets eval hz hadd hpiv y hy

/-- Apply the quotient budget to any cover of the physical exact products.
The kept list may contain every candidate option of the selected events. -/
theorem program_budget (p : Program) {m : Mem} {c : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (m,c))
    (hc : collectOutputs m c p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (kept other targets : List QuadForm)
    (hcover : ∀ w ∈ collectEssMulWedgesExact
      (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs,
      wedge w.1 w.2 ∈ kept ++ other)
    (htargets : ∀ q ∈ targets, InSpan quadXorMod cOutList q)
    (eval : Nat → QuadForm → Bool)
    (hz : ∀ j, eval j qZero = false)
    (hadd : ∀ j x y, eval j (qAdd x y) = bxor (eval j x) (eval j y))
    (hkill : ∀ q ∈ kept, ∀ j < targets.length, eval j q = false)
    (hpiv : ∀ i j, i < targets.length → j < targets.length →
      eval j (nthDef qZero targets i) = (i == j)) :
    targets.length ≤ other.length := by
  refine budget quadXorMod kept other targets eval hz hadd hkill hpiv ?_
  intro q hq
  refine inSpan_mono quadXorMod cOutList ?_ (htargets q hq)
  intro o ho
  obtain ⟨idx, _, rfl⟩ := List.mem_map.mp ho
  refine inSpan_mono quadXorMod _ ?_ (ExactProducts.spans_outputs p hr hc _ _)
  intro v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  exact inSpan_mem quadXorMod _ (hcover w hw)

/-- A functional annihilating every option after contraction also annihilates
each required output contraction. A dual that evaluates to one on a partner
unit vector therefore rules out that input pairing. -/
theorem contracted_annihilator (p : Program) {m : Mem} {c : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (m,c))
    (hc : collectOutputs m c p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (u : Fin 32) (i j : Fin 4) (f : LinVec → Bool)
    (hz : f vZero = false)
    (ha : ∀ x y, f (vAdd x y) = bxor (f x) (f y))
    (hkill : ∀ w ∈ collectEssMulWedgesExact
      (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs,
      f (iota (wedge w.1 w.2) u) = false) :
    f (iota (cOut i j) u) = false := by
  obtain ⟨mask, _, heq⟩ := ExactProducts.spans_outputs p hr hc i j
  rw [← heq]
  apply eval_comb_false_of_all_false quadXorMod _ (fun q => f (iota q u)) hz
    (fun x y => ha (iota x u) (iota y u))
  intro q hq
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
  exact hkill w hw

end Matmul4x4.Proofs.ExteriorQuotient
