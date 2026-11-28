import Matmul4x4.Proofs.CharacterRows

namespace Matmul4x4.Proofs.LocalBranch
open Pigeonhole CharacterRows

abbrev F := Fin 16
def plus (a b : F) : F := ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by decide)⟩

private theorem table : (finList 16).all (fun a => (finList 16).all (fun b =>
    decide ((plus a b).val = 0 ↔ a=b) && (finList 16).all (fun t =>
    decide (charBit (plus a b) t = bxor (charBit a t) (charBit b t)))))=true := by
  set_option maxRecDepth 16384 in
  set_option maxHeartbeats 3000000 in decide

/-- A full-rank local tag list admits at most one character selecting every tag. -/
theorem unique_full (tags : List F) (rank : ∀ f : F, 0<f.val → tags.any (charBit f)=true)
    (a b : F) (ha : ∀ t∈tags, charBit a t=true) (hb : ∀ t∈tags, charBit b t=true) : a=b := by
  have test := forall_fin_of_all _ (forall_fin_of_all _ table a) b
  simp only [Bool.and_eq_true_iff] at test
  apply Classical.byContradiction
  intro ne
  have nz : 0<(plus a b).val := by
    have nq : (plus a b).val≠0 := fun h => ne ((of_decide_eq_true test.1).mp h)
    omega
  obtain ⟨t,ht,selected⟩ := List.any_eq_true.mp (rank _ nz)
  have same := of_decide_eq_true (forall_fin_of_all _ test.2 t)
  rw [ha t ht,hb t ht] at same
  rw [same] at selected
  contradiction

private theorem singleton_sum (a : F) (xs : List F) (nd : xs.Nodup) :
    sumList (fun f => if f=a then 1 else 0) xs ≤ 1 := by
  induction xs with
  | nil => simp [sumList]
  | cons f xs ih =>
    rw [sumList_cons]
    by_cases eq : f=a
    · subst f
      have hz := sumList_le (fun f : F => if f=a then 1 else 0) (fun _=>0) xs (by
        intro f hf
        have ne : f≠a := fun h => (List.nodup_cons.mp nd).1 (h ▸ hf)
        simp [ne])
      simp only [sumList_const,Nat.zero_mul] at hz
      simp only [ite_true]; omega
    · simp [eq,ih (List.nodup_cons.mp nd).2]

/-- For U distinct near characters, the local branch excess of four fully
independent incident tags is at most U+1. -/
theorem four_sum (tags near : List F) (four : tags.length=4) (nd : near.Nodup)
    (rank : ∀ f : F, 0<f.val → tags.any (charBit f)=true) :
    sumList (fun f => (tags.filter (charBit f)).length - 2) near ≤ near.length+1 := by
  let degree := fun f => (tags.filter (charBit f)).length
  have cap (f : F) : degree f ≤ 4 := by simpa [degree,four] using List.length_filter_le (charBit f) tags
  by_cases ex : ∃ a, degree a=4
  · obtain ⟨a,ha⟩ := ex
    have all_a := List.length_filter_eq_length_iff.mp (ha.trans four.symm)
    have bound := sumList_le (fun f => degree f - 2) (fun f => 1 + if f=a then 1 else 0) near (by
      intro f _
      by_cases e : f=a
      · subst f; simp [ha]
      · have lt : degree f ≠ 4 := fun h => e (unique_full tags rank _ _
            (List.length_filter_eq_length_iff.mp (h.trans four.symm)) all_a)
        have hc := cap f
        simp only [ite_eq_right e]; omega)
    rw [sumList_add,sumList_const,Nat.one_mul] at bound
    exact Nat.le_trans bound (Nat.add_le_add_left (singleton_sum a near nd) _)
  · have h := sumList_le (fun f => degree f - 2) (fun _=>1) near (by
      intro f _
      have ne : degree f ≠ 4 := fun h => ex ⟨f,h⟩
      have hc := cap f
      omega)
    rw [sumList_const,Nat.one_mul] at h
    exact Nat.le_trans h (by omega)

end Matmul4x4.Proofs.LocalBranch
