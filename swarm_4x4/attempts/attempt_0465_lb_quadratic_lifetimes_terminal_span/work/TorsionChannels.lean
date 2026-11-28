import Matmul4x4.Proofs.PrimeQuadraticCut
import Matmul4x4.Proofs.CutwidthM1

namespace Matmul4x4.Proofs.TorsionChannels

open Spec SpaceTime PrimeQuadraticCut TierDecomp Pigeonhole CutwidthM1

def inCyclic (w₁ w₂ : Monom → Int) (g₁ g₂ : Int) (v : Poly) : Prop :=
  ∃ k : Int, pairing w₁ v % 4 = (k * g₁) % 4 ∧
             pairing w₂ v % 4 = (k * g₂) % 4

private theorem cyclic_add (w₁ w₂ : Monom → Int) (g₁ g₂ : Int) (v u : Poly)
    (hv : inCyclic w₁ w₂ g₁ g₂ v) (hu : inCyclic w₁ w₂ g₁ g₂ u) :
    inCyclic w₁ w₂ g₁ g₂ (polyAdd v u) := by
  obtain ⟨k, hv₁, hv₂⟩ := hv
  obtain ⟨l, hu₁, hu₂⟩ := hu
  refine ⟨k + l, ?_, ?_⟩
  · rw [polyAdd, pairing_addSign, Int.one_mul, Int.add_emod, hv₁, hu₁,
        ← Int.add_emod, Int.add_mul]
  · rw [polyAdd, pairing_addSign, Int.one_mul, Int.add_emod, hv₂, hu₂,
        ← Int.add_emod, Int.add_mul]

private theorem cyclic_sub (w₁ w₂ : Monom → Int) (g₁ g₂ : Int) (v u : Poly)
    (hv : inCyclic w₁ w₂ g₁ g₂ v) (hu : inCyclic w₁ w₂ g₁ g₂ u) :
    inCyclic w₁ w₂ g₁ g₂ (polySub v u) := by
  obtain ⟨k, hv₁, hv₂⟩ := hv
  obtain ⟨l, hu₁, hu₂⟩ := hu
  refine ⟨k - l, ?_, ?_⟩
  · rw [polySub, pairing_addSign, Int.neg_one_mul, ← Int.sub_eq_add_neg,
        Int.sub_emod, hv₁, hu₁, ← Int.sub_emod, Int.sub_mul]
  · rw [polySub, pairing_addSign, Int.neg_one_mul, ← Int.sub_eq_add_neg,
        Int.sub_emod, hv₂, hu₂, ← Int.sub_emod, Int.sub_mul]

private theorem no_cyclic (g₁ g₂ k l : Int)
    (h₁ : (k * g₁) % 4 = 2) (h₂ : (k * g₂) % 4 = 0)
    (h₃ : (l * g₁) % 4 = 0) (h₄ : (l * g₂) % 4 = 2) : False := by
  let res (x : Int) : Fin 4 :=
    ⟨(x % 4).toNat, by omega⟩
  have eval (x y : Int) : (((res x * res y).val : Nat) : Int) = (x * y) % 4 := by
    change ((((x % 4).toNat * (y % 4).toNat) % 4 : Nat) : Int) = _
    push_cast
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    exact (Int.mul_emod x y 4).symm
  have eq (x y : Int) (r : Fin 4) (h : (x * y) % 4 = (r.val : Int)) :
      res x * res y = r := by
    apply Fin.ext
    have hv := eval x y
    omega
  have checked : ∀ a b x y : Fin 4,
      x * a = 2 → x * b = 0 → y * a = 0 → y * b = 2 → False := by decide
  exact checked _ _ _ _ (eq _ _ 2 h₁) (eq _ _ 0 h₂) (eq _ _ 0 h₃) (eq _ _ 2 h₄)

/-- Independent order-two output projections rule out one cyclic group
of expensive-read residues. Zero cheap and fresh residues fit every cyclic group. -/
theorem independent_even_outputs (w₁ w₂ : Monom → Int) (g₁ g₂ : Int)
    (S : Nat) (post : List Inst) {m f : Mem} {c cf a b : Nat} {v u : Poly}
    (hr : runOps m c post = some (f, cf))
    (hstart : ∀ d t, d ≤ S → memGet m d = some t →
      pairing w₁ t % 4 = 0 ∧ pairing w₂ t % 4 = 0)
    (ha : a ≤ S) (hb : b ≤ S)
    (hv : memGet f a = some v) (hu : memGet f b = some u)
    (h₁ : pairing w₁ v % 4 = 2) (h₂ : pairing w₂ v % 4 = 0)
    (h₃ : pairing w₁ u % 4 = 0) (h₄ : pairing w₂ u % 4 = 2) :
    ¬ Covered (inCyclic w₁ w₂ g₁ g₂) (inCyclic w₁ w₂ g₁ g₂) S m c post := by
  intro cover
  have start : ∀ d t, d ≤ S → memGet m d = some t → inCyclic w₁ w₂ g₁ g₂ t := by
    intro d t hd ht
    obtain ⟨he₁, he₂⟩ := hstart d t hd ht
    exact ⟨0, by simp [he₁], by simp [he₂]⟩
  have final := cheap_final _ S (cyclic_add w₁ w₂ g₁ g₂) (cyclic_sub w₁ w₂ g₁ g₂) post hr start cover
  obtain ⟨k, hk₁, hk₂⟩ := final _ _ ha hv
  obtain ⟨l, hl₁, hl₂⟩ := final _ _ hb hu
  exact no_cyclic g₁ g₂ k l (hk₁.symm.trans h₁) (hk₂.symm.trans h₂)
    (hl₁.symm.trans h₃) (hl₂.symm.trans h₄)

private def stepPayloads (S : Nat) (m : Mem) (i : Inst) : List Poly :=
  ((instSrcs i).filter (fun a => S < a)).filterMap (memGet m)

def expensivePayloads (S : Nat) (m : Mem) (c : Nat) : List Inst → List Poly
  | [] => []
  | i :: rest => stepPayloads S m i ++
      match stepInst m c i with
      | none => []
      | some (next, cn) => expensivePayloads S next cn rest

private theorem gt_filter_length (S : Nat) (xs : List Nat) :
    (xs.filter (fun a => S < a)).length = countGt S xs := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    unfold countGt at ih ⊢
    by_cases h : S < a <;> simp [List.filter, sumList_cons, b2n, h, ih, Nat.add_comm]

theorem payload_length_le_reads (S : Nat) (m : Mem) (c : Nat) (post : List Inst) :
    (expensivePayloads S m c post).length ≤ countGt S (allSrcs post) := by
  induction post generalizing m c with
  | nil => simp [expensivePayloads, allSrcs]
  | cons i rest ih =>
    have hs : (stepPayloads S m i).length ≤ countGt S (instSrcs i) := by
      rw [← gt_filter_length]
      exact List.length_filterMap_le _ _
    simp only [expensivePayloads, List.length_append, allSrcs, countGt_append]
    split
    · simp at *; omega
    · exact Nat.add_le_add hs (ih _ _)

private theorem covered_of_payloads (P : Poly → Prop) (S : Nat) (post : List Inst)
    {m : Mem} {c : Nat} (hfresh : Covered (fun _ => True) P S m c post)
    (hread : ∀ v ∈ expensivePayloads S m c post, P v) :
    Covered P P S m c post := by
  induction post generalizing m c with
  | nil => trivial
  | cons i rest ih =>
    simp only [Covered] at hfresh ⊢
    simp only [expensivePayloads] at hread
    split at hfresh <;> rename_i he
    · exact hfresh.2.elim
    · simp only [he] at hread
      refine ⟨?_, hfresh.2.1, ih hfresh.2.2 (fun v hv => hread v (List.mem_append_right _ hv))⟩
      intro a v ha hS hm
      apply hread v
      apply List.mem_append_left
      apply List.mem_filterMap.mpr
      exact ⟨a, List.mem_filter.mpr ⟨ha, by simpa using hS⟩, hm⟩

private theorem cover_mono (P Q : Poly → Prop) (h : ∀ t, P t → Q t)
    (S : Nat) (post : List Inst) {m : Mem} {c : Nat}
    (hfresh : Covered (fun _ => True) P S m c post) :
    Covered (fun _ => True) Q S m c post := by
  induction post generalizing m c with
  | nil => trivial
  | cons i rest ih =>
    simp only [Covered] at hfresh ⊢
    split at hfresh
    · exact hfresh.2.elim
    · refine ⟨fun _ _ _ _ _ => trivial, ?_, ih hfresh.2.2⟩
      cases i <;> simp only at hfresh ⊢ <;> try trivial
      intro t ht
      exact h t (hfresh.2.1 t ht)

/-- Two independent order-two output residues require at least two actual
above-tier instruction read occurrences, when all fresh products vanish. -/
theorem two_expensive_payloads (w₁ w₂ : Monom → Int)
    (S : Nat) (post : List Inst) {m f : Mem} {c cf a b : Nat} {v u : Poly}
    (hr : runOps m c post = some (f, cf))
    (hstart : ∀ d t, d ≤ S → memGet m d = some t →
      pairing w₁ t % 4 = 0 ∧ pairing w₂ t % 4 = 0)
    (hfresh : Covered (fun _ => True)
      (fun t => pairing w₁ t % 4 = 0 ∧ pairing w₂ t % 4 = 0) S m c post)
    (ha : a ≤ S) (hb : b ≤ S)
    (hv : memGet f a = some v) (hu : memGet f b = some u)
    (h₁ : pairing w₁ v % 4 = 2) (h₂ : pairing w₂ v % 4 = 0)
    (h₃ : pairing w₁ u % 4 = 0) (h₄ : pairing w₂ u % 4 = 2) :
    2 ≤ (expensivePayloads S m c post).length := by
  have weaken (g₁ g₂ : Int) :
      Covered (fun _ => True) (inCyclic w₁ w₂ g₁ g₂) S m c post :=
    cover_mono _ _ (fun t ht => ⟨0, by simp [ht.1], by simp [ht.2]⟩) _ _ hfresh
  cases hp : expensivePayloads S m c post with
  | nil =>
    exact False.elim (independent_even_outputs w₁ w₂ 0 0 S post hr hstart ha hb hv hu
      h₁ h₂ h₃ h₄ (covered_of_payloads _ _ _ (weaken 0 0) (by simp [hp])))
  | cons carrier tail =>
    cases tail with
    | nil =>
      let g₁ := pairing w₁ carrier
      let g₂ := pairing w₂ carrier
      have hread : ∀ t ∈ expensivePayloads S m c post, inCyclic w₁ w₂ g₁ g₂ t := by
        intro t ht
        have same : t = carrier := by simpa [hp] using ht
        subst t
        exact ⟨1, by simp [g₁], by simp [g₂]⟩
      exact False.elim (independent_even_outputs w₁ w₂ g₁ g₂ S post hr hstart ha hb hv hu
        h₁ h₂ h₃ h₄ (covered_of_payloads _ _ _ (weaken g₁ g₂) hread))
    | cons => simp

end Matmul4x4.Proofs.TorsionChannels

#print axioms Matmul4x4.Proofs.TorsionChannels.two_expensive_payloads
