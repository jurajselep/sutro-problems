import Matmul4x4.Proofs.FourUse

namespace Matmul4x4.Proofs.ExactProducts

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Classical

private theorem step_live_subset (m m' : Mem) (i : Inst) {xs ys : List Nat}
    (h : xs ⊆ ys) : stepQLiveExact m m' i xs ⊆ stepQLive i ys := by
  have hrem : (xs.filter fun a => decide (a ≠ instDst i)) ⊆
      (ys.filter fun a => decide (a ≠ instDst i)) := by
    intro a ha
    obtain ⟨hx, hn⟩ := mem_filter_imp _ ha
    exact mem_filter_of _ (h hx) hn
  have hstay : ∀ a ∈ xs, a ≠ instDst i → a ∈ stepQLive i ys := by
    intro a ha hn
    have hy := h ha
    have hr := mem_filter_of (fun b => decide (b ≠ instDst i)) hy (decide_eq_true hn)
    cases i <;> simp only [stepQLive, instDst] at hr ⊢
    all_goals first | exact hr | (split <;> simp_all)
  cases i with
  | mul => exact hrem
  | copy d s | add d s t | sub d s t =>
    intro a ha
    simp only [stepQLiveExact, instDst] at ha
    split at ha
    · rename_i hd
      have hdy := decide_eq_true (h (of_decide_eq_true hd))
      simp only [instDst] at hdy hrem hstay
      have hr := fun x (hx : x ∈ xs.filter (fun x => decide (x ≠ d))) =>
        hstay x (mem_filter_imp _ hx).1 (of_decide_eq_true (mem_filter_imp _ hx).2)
      split at ha
      · split at ha
        · exact hr _ ha
        · rcases List.mem_append.mp ha with hs | ht
          · have hh := (mem_filter_imp _ hs).1
            simp_all [stepQLive, instDst, instSrcs] <;> omega
          · exact hr _ ht
      · exact hr _ ha
    · apply hstay _ ha
      intro e
      subst a
      exact ‹¬decide (d ∈ xs) = true› (decide_eq_true ha)

private theorem live_subset (ops : List Inst) (m : Mem) (out : List Nat) :
    qLiveExactBefore m ops out ⊆ qLiveBefore ops out := by
  induction ops generalizing m with
  | nil => exact fun _ h => h
  | cons i rest ih =>
    simp only [qLiveExactBefore, qLiveBefore]
    split
    · simp
    · exact step_live_subset _ _ _ (ih _)

theorem sublist (ops : List Inst) (m : Mem) (out : List Nat) :
    (collectEssMulWedgesExact m ops out).Sublist (collectEssMulWedges m ops out) := by
  induction ops generalizing m with
  | nil => exact .slnil
  | cons i rest ih =>
    simp only [collectEssMulWedgesExact, collectEssMulWedges]
    cases hs : stepInst m 0 i with
    | none => simp
    | some result =>
      obtain ⟨m', cost⟩ := result
      cases i with
      | copy | add | sub => exact ih m'
      | mul d s t =>
        cases h₁ : memGet m s <;> cases h₂ : memGet m t <;> cases h₃ : memGet m' d
        all_goals simp only [h₁, h₂, h₃]
        all_goals try exact ih m'
        rename_i v₁ v₂ p
        by_cases he : d ∈ qLiveExactBefore m' rest out ∧ qOfPoly p ≠ qZero
        · have ho : d ∈ qLiveBefore rest out ∧ qOfPoly p ≠ qZero :=
            ⟨live_subset rest m' out he.1, he.2⟩
          simp only [decide_eq_true he, decide_eq_true ho, ite_true]
          exact .cons_cons _ (ih m')
        · simp only [decide_eq_false he, Bool.false_eq_true, ite_false]
          split
          · exact .cons _ (ih m')
          · exact ih m'

theorem spans_outputs (p : Program) {m : Mem} {c : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (m,c))
    (hc : collectOutputs m c p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (i j : Fin 4) :
    InSpan quadXorMod
      ((collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).map
        (fun w => wedge w.1 w.2)) (cOut i j) := by
  have hsp := essMulWedgesExact_span_outputs p.ops _ m 0 c p.outputs [] hr
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
    (fun a _ v hm => by
      rw [(initMem_validDeg_and_qZero p.inputs a v hm).2]
      exact inSpan_zero quadXorMod [])
  simp only [List.nil_append] at hsp
  obtain ⟨hlen, _, hnth⟩ := collectOutputs_props p.outputs hc
  rw [expectedMatmulOutputs4_len] at hlen
  let idx := 4 * i.val + j.val
  have hi : idx < p.outputs.length := by rw [hlen]; omega
  rw [← qOfPoly_expected i j]
  exact hsp (nthDef 0 p.outputs idx) (nthDef_mem 0 p.outputs idx hi) _ (hnth idx hi)

end Matmul4x4.Proofs.ExactProducts
