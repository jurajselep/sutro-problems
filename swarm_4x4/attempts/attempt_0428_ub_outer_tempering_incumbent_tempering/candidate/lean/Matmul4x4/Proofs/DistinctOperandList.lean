import Matmul4x4.Proofs.UntouchedRank

namespace Matmul4x4.Proofs.DistinctOperandList

open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole

def operandList : List (LinVec × LinVec) → List LinVec
  | [] => []
  | w :: ws => w.1 :: w.2 :: operandList ws

theorem operandList_length (ws : List (LinVec × LinVec)) :
    (operandList ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [operandList, ih, Nat.mul_add]

theorem operandList_subset (ws : List (LinVec × LinVec)) (xs : List LinVec)
    (h : ∀ w ∈ ws, w.1 ∈ xs ∧ w.2 ∈ xs) : ∀ v ∈ operandList ws, v ∈ xs := by
  induction ws with
  | nil => simp [operandList]
  | cons w ws ih =>
    intro v hv
    simp only [operandList, List.mem_cons] at hv
    rcases hv with rfl | rfl | ht
    · exact (h w (List.Mem.head _)).1
    · exact (h w (List.Mem.head _)).2
    · exact ih (fun w' hw => h w' (List.Mem.tail _ hw)) v ht

private noncomputable def shares (e : LinVec) (w : LinVec × LinVec) : Bool :=
  @decide (w.1 = e ∨ w.2 = e) (Classical.propDecidable _)

private theorem shares_iff (e : LinVec) (w : LinVec × LinVec) :
    shares e w = true ↔ w.1 = e ∨ w.2 = e := by
  classical
  exact @decide_eq_true_iff (w.1 = e ∨ w.2 = e) (Classical.propDecidable _)

private theorem has_operand (e : LinVec) (ws : List (LinVec × LinVec)) (he : e ∈ operandList ws) :
    1 ≤ (ws.filter (shares e)).length := by
  induction ws with
  | nil => simp [operandList] at he
  | cons w ws ih =>
    simp only [operandList, List.mem_cons] at he
    by_cases hh : shares e w = true
    · simp [hh]
    · simp only [List.filter_cons, hh, Bool.false_eq_true, ↓reduceIte]
      apply ih
      rcases he with h | h | h
      · exact False.elim (hh ((shares_iff e w).2 (Or.inl h.symm)))
      · exact False.elim (hh ((shares_iff e w).2 (Or.inr h.symm)))
      · exact h

private theorem nodup_of_le_one (ws : List (LinVec × LinVec))
    (hnz : ∀ w ∈ ws, wedge w.1 w.2 ≠ qZero)
    (hcount : ∀ e, (ws.filter (shares e)).length ≤ 1) : NoDup (operandList ws) := by
  induction ws with
  | nil => trivial
  | cons w ws ih =>
    have hex (e : LinVec) (hs : shares e w = true) : e ∉ operandList ws := by
      intro he
      have h := hcount e
      have h' := has_operand e ws he
      simp only [List.filter_cons, hs, ↓reduceIte, List.length_cons] at h
      omega
    have h1 := hex w.1 ((shares_iff _ _).2 (Or.inl rfl))
    have h2 := hex w.2 ((shares_iff _ _).2 (Or.inr rfl))
    have h12 : w.1 ≠ w.2 := by
      intro hh
      exact hnz w (List.Mem.head _) (by rw [hh, wedge_self])
    refine ⟨?_, h2, ih (fun w' h => hnz w' (List.Mem.tail _ h)) ?_⟩
    · simpa [List.mem_cons] using And.intro h12 h1
    · intro e
      have h := hcount e
      cases hs : shares e w <;> simp only [List.filter_cons, hs, ↓reduceIte, List.length_cons, Bool.false_eq_true] at h <;> omega

theorem noDup_operands_30 (ws : List (LinVec × LinVec)) (hlen : ws.length = 30)
    (hnz : ∀ w ∈ ws, wedge w.1 w.2 ≠ qZero)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) :
    NoDup (operandList ws) := by
  apply nodup_of_le_one ws hnz
  intro e
  have h := UntouchedRank.outside_shared_ge_29 e (shares e) ws
    (fun w _ hw => (shares_iff e w).1 hw) hspan
  omega

open Matmul4x4.Spec Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp

theorem valid_noDup_operands_30 (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hlen : (collectEssMulWedges (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).length = 30)
    (hnz : ∀ w ∈ collectEssMulWedges (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs, wedge w.1 w.2 ≠ qZero) :
    NoDup (operandList (collectEssMulWedges (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs)) := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  have hvd : ∀ a v, memGet initMem a = some v → ValidDeg v :=
    fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1
  apply noDup_operands_30 _ hlen hnz
  have hsp := essMulWedges_span_outputs p.ops initMem finalMem 0 opsCost p.outputs [] hrun hvd
    (fun a _ v hm => by
      rw [(initMem_validDeg_and_qZero p.inputs a v hm).2]
      exact inSpan_zero quadXorMod [])
  simp only [List.nil_append] at hsp
  obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
  rw [expectedMatmulOutputs4_len] at hlen_out
  intro i j
  let idx := 4 * i.val + j.val
  have hidx : idx < p.outputs.length := by rw [hlen_out]; omega
  rw [← qOfPoly_expected i j]
  exact hsp (nthDef 0 p.outputs idx) (nthDef_mem 0 p.outputs idx hidx) _ (hnth_out idx hidx)

end Matmul4x4.Proofs.DistinctOperandList
