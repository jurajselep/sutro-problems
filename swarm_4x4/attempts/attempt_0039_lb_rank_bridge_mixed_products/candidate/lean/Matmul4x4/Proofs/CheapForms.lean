import Matmul4x4.Proofs.FreshForms
import Matmul4x4.Proofs.CheapScan

namespace Matmul4x4.Proofs.CheapForms

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Classical

/-- Apply the character incidence inequality to both operand covers supplied
    by the scan for tier `S`, including the slack from repeated operands. -/
theorem cheap_reads_rounded (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedges m p.ops p.outputs
    ∀ frequent : List LinVec, frequent.Nodup →
      (∀ e ∈ frequent, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) →
      208 + 2 * ((5 * frequent.length + 3) / 4) + 2 * (buildCreations m [] p.ops).length ≤
        opsReadsAbove 0 p + traceMulQZero S m p.ops + S + 2 * ws.length := by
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
  obtain ⟨full, cheap, hfull, hcheap, hcost⟩ := CheapScan.covers S p hr
  have h1 := FreshForms.frequent_operand_cover ws full frequent hspan hfull hnd hfreq
  have h2 := FreshForms.frequent_operand_cover ws cheap frequent hspan hcheap hnd hfreq
  change 2 * (ws.length + (buildCreations m [] p.ops).length) + full.length + cheap.length ≤
    opsReadsAbove 0 p + traceMulQZero S m p.ops + 32 + S at hcost
  have hfull_round : 120 + (5 * frequent.length + 3) / 4 ≤ full.length + 2 * ws.length := by
    omega
  have hcheap_round : 120 + (5 * frequent.length + 3) / 4 ≤ cheap.length + 2 * ws.length := by
    omega
  change 208 + 2 * ((5 * frequent.length + 3) / 4) + 2 * (buildCreations m [] p.ops).length ≤
    opsReadsAbove 0 p + traceMulQZero S m p.ops + S + 2 * ws.length
  omega

theorem cheap_reads (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedges m p.ops p.outputs
    ∀ frequent : List LinVec, frequent.Nodup →
      (∀ e ∈ frequent, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) →
      416 + 5 * frequent.length + 4 * (buildCreations m [] p.ops).length ≤
        2 * (opsReadsAbove 0 p + traceMulQZero S m p.ops + S) + 4 * ws.length := by
  dsimp only
  intro frequent hnd hfreq
  have h := cheap_reads_rounded S p hr hc frequent hnd hfreq
  omega

end Matmul4x4.Proofs.CheapForms
