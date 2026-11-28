import Matmul4x4.Proofs.CopyCharge
import Matmul4x4.Proofs.UntouchedRank
import Matmul4x4.Proofs.NearTierCovers

namespace Matmul4x4.Proofs.FourCellHall

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.HighOperandLog
open Classical

/-- A direction uses one supply vertex even when four required products read
    it at an untouched high input's original address. -/
theorem compressed_cover (S : Nat) (hS : 1 ≤ S) (p : Program) {f : Mem} {cf : Nat}
    (hin : p.inputs.length = 32) (hpos : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd : NoDup p.inputs)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      cc.length + (if traceNonMulQZero S m p.ops < 32-S then 3 else 0) ≤
        S + traceMulQZero S m p.ops + traceNonMulQZero 1 m p.ops + cancellationReads m p.ops := by
  intro m ws
  by_cases short : traceNonMulQZero S m p.ops < 32-S
  · obtain ⟨e, hfour⟩ := UntouchedRank.repeated_high_supply S p hin hpos hnd hr hc short
    obtain ⟨events, hmem, hcap⟩ := CopyCharge.paired_events S hS p hr
    let reads := highMulDirections S m p.ops
    let keep := reads.filter (fun x => !(decide (x = e)))
    have hcount : 4 ≤ (reads.filter (fun x => decide (x = e))).length := by
      simpa only [← List.countP_eq_length_filter, reads, m] using hfour
    have part := filter_partition_length (fun x : LinVec => decide (x = e))
      (fun x => !(decide (x = e))) reads (fun _ _ => rfl)
    change reads.length = (reads.filter (fun x => decide (x = e))).length + keep.length at part
    have hlen := length_highMulDirections S m p.ops
    change reads.length = _ at hlen
    have sub : events ++ reads ⊆ events ++ (e :: keep) := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ h
      · apply List.mem_append_right
        by_cases he : x = e
        · exact List.mem_cons.mpr (Or.inl he)
        · exact List.mem_cons.mpr (Or.inr (List.mem_filter.mpr ⟨h, by simp [he]⟩))
    refine ⟨events ++ (e :: keep), fun w hw => ⟨sub (hmem w hw).1, sub (hmem w hw).2⟩, ?_⟩
    simp only [List.length_append, List.length_cons, ite_eq_left short]
    change events.length ≤ S + traceNonMulQZero 1 m p.ops + cancellationReads m p.ops at hcap
    omega
  · obtain ⟨cc, hmem, hcap⟩ := CopyCharge.paired_cover S hS p hr
    exact ⟨cc, hmem, by simpa only [ite_eq_right short, Nat.add_zero, m] using hcap⟩

/-- Distinct demanded directions match distinct occurrences of the same
    direction among the supply vertices. -/
theorem match_supply (demand supply : List LinVec) (covers : demand ⊆ supply) :
    ∃ port : {x // x ∈ demand} → Fin supply.length,
      (∀ x, supply[port x] = x.val) ∧ Function.Injective port := by
  have locate (x : {x // x ∈ demand}) : ∃ i : Fin supply.length, supply[i] = x.val :=
    by
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (covers x.property)
      exact ⟨⟨i, hi⟩, he⟩
  let port := fun x => (locate x).choose
  have hport (x : {x // x ∈ demand}) : supply[port x] = x.val := (locate x).choose_spec
  refine ⟨port, hport, ?_⟩
  intro x y h
  apply Subtype.ext
  calc
    x.val = supply[port x] := (hport x).symm
    _ = supply[port y] := congrArg (fun i : Fin supply.length => supply[i]) h
    _ = y.val := hport y

/-- A matching from the distinct exact-product directions of a valid trace
    into the compressed supply graph. -/
theorem trace_matching (S : Nat) (hS : 1 ≤ S) (p : Program) {f : Mem} {cf : Nat}
    (hin : p.inputs.length = 32) (hpos : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd : NoDup p.inputs)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let demand := (collectEssMulWedgesExact m p.ops p.outputs).flatMap (fun w => [w.1, w.2])
    ∃ supply : List LinVec,
      supply.length + (if traceNonMulQZero S m p.ops < 32-S then 3 else 0) ≤
        S + traceMulQZero S m p.ops + traceNonMulQZero 1 m p.ops + cancellationReads m p.ops ∧
      ∃ port : {x // x ∈ demand} → Fin supply.length,
        (∀ x, supply[port x] = x.val) ∧ Function.Injective port := by
  intro m demand
  obtain ⟨supply, hcov, hcount⟩ := compressed_cover S hS p hin hpos hnd hr hc
  refine ⟨supply, hcount, match_supply demand supply ?_⟩
  intro x hx
  obtain ⟨w, hw, hx⟩ := List.mem_flatMap.mp hx
  rcases List.mem_cons.mp hx with he | ht
  · exact he ▸ (hcov w hw).1
  · have he : x = w.2 := List.mem_singleton.mp ht
    exact he ▸ (hcov w hw).2

/-- Apply the incidence floor to the compressed supply graph. -/
theorem pair_incidence (S : Nat) (hS : 1 ≤ S) (p : Program) {f : Mem} {cf : Nat}
    (hin : p.inputs.length = 32) (hpos : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd : NoDup p.inputs)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∀ freq : List LinVec, freq.Nodup →
      (∀ e ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) →
      NearTierCovers.incidence freq.length ws.length +
        (if traceNonMulQZero S m p.ops < 32-S then 3 else 0) ≤
      S + traceMulQZero S m p.ops + traceNonMulQZero 1 m p.ops +
        cancellationReads m p.ops + 2*ws.length := by
  intro m ws freq nd hf
  obtain ⟨cc, hcov, hlen⟩ := compressed_cover S hS p hin hpos hnd hr hc
  have inc := NearTierCovers.cover_incidence NearTierCovers.stronger ws cc freq
    (ExactProducts.spans_outputs p hr hc) hcov nd hf
  dsimp only [m] at hlen ⊢
  omega

end Matmul4x4.Proofs.FourCellHall
