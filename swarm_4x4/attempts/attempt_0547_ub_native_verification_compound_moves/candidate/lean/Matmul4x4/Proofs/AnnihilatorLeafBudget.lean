import Matmul4x4.Proofs.AllLeafFailures

namespace Matmul4x4.Proofs.AnnihilatorLeafBudget
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection InverseLeaf AllLeafFailures

variable [DecidableEq LinVec]

/-- Distinct physical nonleaves, irrespective of whether their tags are zero. Extra cover
directions have degree zero and never enter this list. -/
def nonleaves (rs : List Row) (ks : List LinVec) :=
  ks.eraseDups.filter (fun x => decide (2≤degree rs x))

theorem mem_nonleaves (rs : List Row) (ks : List LinVec) (x : LinVec) :
    x∈nonleaves rs ks ↔ x∈ks ∧ 2≤degree rs x := by simp [nonleaves]

omit [DecidableEq LinVec] in
private theorem eraseDups_nodup {α : Type} [DecidableEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    constructor
    · simp
    · exact eraseDups_nodup _
termination_by xs.length
decreasing_by
  have := List.length_filter_le (fun b => !(b==x)) xs
  simp only [List.length_cons]
  omega

theorem nonleaves_nodup (rs : List Row) (ks : List LinVec) : (nonleaves rs ks).Nodup :=
  List.Pairwise.filter _ (eraseDups_nodup ks)

noncomputable def incompatible (rs : List Row) (ks : List LinVec) :=
  (leaves rs ks).filter (fun x => decide ((label rs x).tag∉compatibleTags (high rs ks)))

theorem label_of_incident (rs : List Row) (ks : List LinVec) (x : LinVec)
    (hx : x∈leaves rs ks) (r : Row) (hr : r∈rs) (side : r.u=x ∨ r.v=x) :
    (label rs x).tag=r.tag := by
  obtain ⟨_,l,hl⟩ := (mem_leaves rs ks x).mp hx
  rw [label_eq rs x l hl]
  obtain ⟨_,_,pre,s,post,split,htag,_,alone⟩ := hl
  rw [split] at hr
  have no (hm : r∈pre++post) := side.elim (alone r hm).1 (alone r hm).2
  rcases List.mem_append.mp hr with h|h
  · exact (no (List.mem_append_left _ h)).elim
  · rcases List.mem_cons.mp h with rfl|h
    · exact htag.symm
    · exact (no (List.mem_append_right _ h)).elim

private theorem positive_degree (rs : List Row) (r : Row) (x : LinVec) (hr : r∈rs)
    (hi : r.u=x ∨ r.v=x) : 0<degree rs x := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem hr
  rcases hi with h|h <;> simp [degree,sumList_append,sumList,h] <;> omega

/-- Cover all visible products in a nonzero annihilating character by every degree≥2
physical direction and precisely the incompatible leaves visible at that character. -/
theorem visible_floor (rs : List Row) (ks : List LinVec) (f : Fin 16) (hf : 0<f.val)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (dark : ∀ t∈compatibleTags (high rs ks), charBit f t=false) :
    32 ≤ (nonleaves rs ks).length +
      ((incompatible rs ks).filter (fun x => charBit f (label rs x).tag)).length := by
  let seen := (incompatible rs ks).filter (fun x => charBit f (label rs x).tag)
  have hc (r : Row) (hr : r∈rs) (lit : charBit f r.tag=true) :
      r.u∈nonleaves rs ks++seen ∧ r.v∈nonleaves rs ks++seen := by
    obtain ⟨hu,hv⟩ := hk r hr
    have ht : 0<r.tag.val := by
      have hz : ∀ f : Fin 16, charBit f 0=false := by decide
      by_cases z : r.tag=0
      · rw [z,hz] at lit
        contradiction
      · have positive : r.tag.val ≠ 0 := fun e => z (Fin.ext e)
        omega
    have endpoint (x : LinVec) (hx : x∈ks) (side : r.u=x ∨ r.v=x) : x∈nonleaves rs ks++seen := by
      by_cases non : 2≤degree rs x
      · exact List.mem_append_left _ ((mem_nonleaves rs ks x).mpr ⟨hx,non⟩)
      · have pos := positive_degree rs r x hr side
        have hxleaf := (operational_leaf rs ks x).mpr ⟨hx,by omega,r,hr,ht,side⟩
        have tag := label_of_incident rs ks x hxleaf r hr side
        have bad : (label rs x).tag ∉ compatibleTags (high rs ks) := by
          intro good
          have opposite := dark _ good
          exact Bool.noConfusion (lit.symm.trans (tag ▸ opposite))
        apply List.mem_append_right _
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hxleaf,decide_eq_true bad⟩,tag ▸ lit⟩
    exact ⟨endpoint _ hu (Or.inl rfl),endpoint _ hv (Or.inr rfl)⟩
  obtain ⟨_,ab,ba⟩ := f16Mat_invertible f hf
  have rank := invertible_mat4_imDim_32 ab ba (nonleaves rs ks++seen) (fun i => by
    rw [←he f]; exact selected_iota f rs _ hc i)
  simpa only [List.length_append] using rank

omit [DecidableEq LinVec] in
private theorem count_as_sum {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length=sumList (fun x => b2n (p x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih,Nat.add_comm]

omit [DecidableEq LinVec] in
private theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (g : α → β → Nat) :
    sumList (fun x => sumList (g x) ys) xs =
      sumList (fun y => sumList (fun x => g x y) xs) ys := by
  induction xs with
  | nil => simp [sumList_const]
  | cons x xs ih => simp only [sumList_cons,sumList_add,ih]

/-- Sum the rank demand on an annihilating character family. Leaves with compatible
tags and zero-tag leaves cannot contribute. Each incompatible physical leaf consumes at
least one near failure on this very tagging and appears at most K times in the family. -/
theorem annihilator_budget (rs : List Row) (ks : List LinVec) (A : List (Fin 16)) (K : Nat)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (positive : ∀ f∈A, 0<f.val)
    (dark : ∀ f∈A, ∀ t∈compatibleTags (high rs ks), charBit f t=false)
    (hits : ∀ t : Fin 16, 0<t.val → t∉compatibleTags (high rs ks) →
      (A.filter (fun f => charBit f t)).length≤K) :
    A.length*32 ≤ A.length*(nonleaves rs ks).length + K*sumList (misses rs ks) (near rs ks) := by
  let bad := incompatible rs ks
  have floor := sumList_le (fun _ => 32)
    (fun f => (nonleaves rs ks).length + (bad.filter (fun x => charBit f (label rs x).tag)).length)
    A (fun f hf => visible_floor rs ks f (positive f hf) he hk (dark f hf))
  rw [sumList_add,sumList_const,sumList_const,Nat.mul_comm 32 A.length,
    Nat.mul_comm (nonleaves rs ks).length A.length] at floor
  have exchange :
      sumList (fun f => (bad.filter (fun x => charBit f (label rs x).tag)).length) A =
      sumList (fun x => (A.filter (fun f => charBit f (label rs x).tag)).length) bad := by
    simp only [count_as_sum]
    exact sum_swap A bad _
  rw [exchange] at floor
  have visits (x) (hx : x∈bad) : (A.filter (fun f => charBit f (label rs x).tag)).length≤K := by
    obtain ⟨xl,tb⟩ := List.mem_filter.mp hx
    obtain ⟨_,l,hl⟩ := (mem_leaves rs ks x).mp xl
    have ht : 0<(label rs x).tag.val := label_eq rs x l hl ▸ hl.1
    exact hits _ ht (of_decide_eq_true tb)
  have spend := sumList_le _ (fun _ => K) bad visits
  rw [sumList_const] at spend
  have charged : bad.length ≤ sumList (misses rs ks) (near rs ks) :=
    incompatible_leaf_count rs ks he hk
  exact Nat.le_trans floor (Nat.add_le_add_left (Nat.le_trans spend (Nat.mul_le_mul_left K charged)) _)

theorem program_annihilator_budget (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row, rs.map (fun r => (r.u,r.v)) =
      FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      (∀ f, selected f rs=omegaMat4 (f16Mat f)) ∧
      ∀ (ks : List LinVec), (∀ r∈rs, r.u∈ks ∧ r.v∈ks) →
      ∀ (A : List (Fin 16)) (K : Nat), (∀ f∈A, 0<f.val) →
      (∀ f∈A, ∀ t∈compatibleTags (high rs ks), charBit f t=false) →
      (∀ t : Fin 16, 0<t.val → t∉compatibleTags (high rs ks) →
        (A.filter (fun f => charBit f t)).length≤K) →
      A.length*32 ≤ A.length*(nonleaves rs ks).length + K*sumList (misses rs ks) (near rs ks) := by
  obtain ⟨rs,hp,he,_⟩ := program_double_count p hv
  exact ⟨rs,hp,he,fun ks hk A K => annihilator_budget rs ks A K he hk⟩

end Matmul4x4.Proofs.AnnihilatorLeafBudget
