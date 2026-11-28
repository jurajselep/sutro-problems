import Matmul4x4.Proofs.FreshForms
import Matmul4x4.Proofs.CheapScan
import Matmul4x4.Proofs.ExactProducts

namespace Matmul4x4.Proofs.CheapForms

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Classical

/-- Apply the character incidence inequality to both operand covers supplied
    by the scan for tier `S`, including the slack from repeated operands. -/
theorem cheap_reads (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedges m p.ops p.outputs
    ∀ frequent : List LinVec, frequent.Nodup →
      (∀ e ∈ frequent, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) →
      416 + 5 * frequent.length + 4 * (buildCreations m [] p.ops).length ≤
        2 * (opsReadsAbove 0 p + traceMulQZero S m p.ops + S) + 4 * ws.length ∧
      (418 + 5 * frequent.length + 4 * (buildCreations m [] p.ops).length ≤
        2 * (opsReadsAbove 0 p + traceMulQZero S m p.ops + S) + 4 * ws.length ∨
       416 + 5 * frequent.length ≤
        2 * (traceNonMulQZero 0 m p.ops + traceMulQZero S m p.ops + S) + 8 * ws.length) := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let ws := collectEssMulWedges m p.ops p.outputs
  dsimp only
  intro frequent hnd hfreq
  have hvd : ∀ a v, memGet m a = some v → ValidDeg v :=
    fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1
  have hsp := essMulWedges_span_outputs p.ops m f 0 cf p.outputs [] hr hvd
    (fun a _ v hm => by
      rw [(initMem_validDeg_and_qZero p.inputs a v hm).2]
      exact inSpan_zero quadXorMod [])
  simp only [List.nil_append] at hsp
  obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hc
  rw [expectedMatmulOutputs4_len] at hlen_out
  have hspan (i j : Fin 4) : InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j) := by
    let idx := 4 * i.val + j.val
    have hidx : idx < p.outputs.length := by rw [hlen_out]; omega
    rw [← qOfPoly_expected i j]
    exact hsp (nthDef 0 p.outputs idx) (nthDef_mem 0 p.outputs idx hidx) _ (hnth_out idx hidx)
  obtain ⟨full, cheap, hfull, hcheap, hcost, hcharge⟩ := CheapScan.covers S p hr
  have h1 := FreshForms.frequent_operand_cover ws full frequent hspan hfull hnd hfreq
  have h2 := FreshForms.frequent_operand_cover ws cheap frequent hspan hcheap hnd hfreq
  change 480 + 5 * frequent.length ≤ 4 * full.length + 8 * ws.length at h1
  change 480 + 5 * frequent.length ≤ 4 * cheap.length + 8 * ws.length at h2
  change 2 * (ws.length + (buildCreations m [] p.ops).length) + full.length + cheap.length ≤
    opsReadsAbove 0 p + traceMulQZero S m p.ops + 32 + S at hcost
  change (2 * (ws.length + (buildCreations m [] p.ops).length) + full.length + cheap.length <
    opsReadsAbove 0 p + traceMulQZero S m p.ops + 32 + S ∨
    full.length + cheap.length ≤ traceNonMulQZero 0 m p.ops + traceMulQZero S m p.ops + 32 + S) at hcharge
  dsimp only [ws, m] at h1 h2 hcost hcharge ⊢
  constructor
  · omega
  · rcases hcharge with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- The cover of the original product list also covers its backwards-live sublist. -/
theorem cheap_reads_exact (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∀ frequent : List LinVec, frequent.Nodup →
      (∀ e ∈ frequent, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) →
      416 + 5 * frequent.length + 4 * (buildCreations m [] p.ops).length ≤
        2 * (opsReadsAbove 0 p + traceMulQZero S m p.ops + S) + 4 * ws.length ∧
      (418 + 5 * frequent.length + 4 * (buildCreations m [] p.ops).length ≤
        2 * (opsReadsAbove 0 p + traceMulQZero S m p.ops + S) + 4 * ws.length ∨
       416 + 5 * frequent.length ≤
        2 * (traceNonMulQZero 0 m p.ops + traceMulQZero S m p.ops + S) + 8 * ws.length) := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let ws := collectEssMulWedgesExact m p.ops p.outputs
  dsimp only
  intro frequent hnd hfreq
  have hspan := ExactProducts.spans_outputs p hr hc
  have hsub := ExactProducts.sublist p.ops m p.outputs
  have hlen := hsub.length_le
  obtain ⟨full, cheap, hfull, hcheap, hcost, hcharge⟩ := CheapScan.covers S p hr
  have h1 := FreshForms.frequent_operand_cover ws full frequent hspan (fun w hw => hfull w (hsub.subset hw)) hnd hfreq
  have h2 := FreshForms.frequent_operand_cover ws cheap frequent hspan (fun w hw => hcheap w (hsub.subset hw)) hnd hfreq
  change 480 + 5 * frequent.length ≤ 4 * full.length + 8 * ws.length at h1
  change 480 + 5 * frequent.length ≤ 4 * cheap.length + 8 * ws.length at h2
  change 2 * ((collectEssMulWedges m p.ops p.outputs).length + (buildCreations m [] p.ops).length) + full.length + cheap.length ≤
    opsReadsAbove 0 p + traceMulQZero S m p.ops + 32 + S at hcost
  change (2 * ((collectEssMulWedges m p.ops p.outputs).length + (buildCreations m [] p.ops).length) + full.length + cheap.length <
    opsReadsAbove 0 p + traceMulQZero S m p.ops + 32 + S ∨
    full.length + cheap.length ≤ traceNonMulQZero 0 m p.ops + traceMulQZero S m p.ops + 32 + S) at hcharge
  dsimp only [ws, m] at h1 h2 hcost hcharge hlen ⊢
  constructor
  · omega
  · rcases hcharge with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end Matmul4x4.Proofs.CheapForms
