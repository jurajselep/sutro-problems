import Matmul4x4.Proofs.SpaceTime

namespace Matmul4x4.Proofs.PrimeQuadraticCut
open Spec SpaceTime TierDecomp Pigeonhole

/-- Integer linear combination of coefficients, before reduction modulo a prime. -/
def pairing (weight : Monom → Int) : Poly → Int
  | [] => 0
  | (m, c) :: rest => weight m * c + pairing weight rest

theorem pairing_insert (weight : Monom → Int) (m : Monom) (c : Int) (p : Poly) :
    pairing weight (polyInsert m c p) = pairing weight p + weight m * c := by
  induction p with
  | nil =>
    by_cases hc : c = 0 <;> simp [polyInsert, pairing, hc]
  | cons head tail ih =>
    obtain ⟨n, d⟩ := head
    by_cases h : m = n
    · subst n
      by_cases hz : d + c = 0
      · simp [polyInsert, pairing, hz]
        have hzero : weight m * d + weight m * c = 0 := by
          rw [← Int.mul_add, hz, Int.mul_zero]
        omega
      · simp [polyInsert, pairing, hz, Int.mul_add]
        omega
    · simp only [polyInsert, beq_iff_eq, ite_eq_right h]
      split <;> rename_i hm
      · by_cases hc : c = 0 <;> simp [hc, pairing]
        omega
      · simp only [pairing, ih]
        omega

theorem pairing_addSign (weight : Monom → Int) (p q : Poly) (sign : Int) :
    pairing weight (polyAddSign p q sign) =
      pairing weight p + sign * pairing weight q := by
  induction q generalizing p with
  | nil => simp [polyAddSign, pairing]
  | cons head tail ih =>
    obtain ⟨m, c⟩ := head
    change pairing weight (polyAddSign (polyInsert m (sign * c) p) tail sign) = _
    rw [ih, pairing_insert]
    simp only [pairing, Int.mul_add, Int.mul_left_comm sign]
    omega

def residue (modulus : Int) (weight : Monom → Int) (p : Poly) : Int :=
  pairing weight p % modulus

theorem residue_add_zero (modulus : Int) (weight : Monom → Int) (p q : Poly)
    (hp : residue modulus weight p = 0) (hq : residue modulus weight q = 0) :
    residue modulus weight (polyAdd p q) = 0 := by
  unfold residue at *
  rw [polyAdd, pairing_addSign, Int.one_mul, Int.add_emod, hp, hq]
  simp

theorem residue_sub_zero (modulus : Int) (weight : Monom → Int) (p q : Poly)
    (hp : residue modulus weight p = 0) (hq : residue modulus weight q = 0) :
    residue modulus weight (polySub p q) = 0 := by
  unfold residue at *
  rw [polySub, pairing_addSign, Int.neg_one_mul, ← Int.sub_eq_add_neg,
    Int.sub_emod, hp, hq]
  simp

/-- Quadratic generators of a suffix: actual multiplication results and actual
    expensive read values. This predicate allows any additive closure. -/
def Covered (Read Product : Poly → Prop) (S : Nat) (m : Mem) (c : Nat) : List Inst → Prop
  | [] => True
  | i :: rest =>
    (∀ a v, a ∈ instSrcs i → S < a → memGet m a = some v → Read v) ∧
    match stepInst m c i with
    | none => False
    | some (next, cn) =>
      (match i with
        | .mul d _ _ => ∀ v, memGet next d = some v → Product v
        | _ => True) ∧ Covered Read Product S next cn rest

/-- Every cheap final cell belongs to an additive closure containing cheap
    cut cells, actual fresh products and expensive suffix read values. -/
theorem cheap_final (P : Poly → Prop) (S : Nat)
    (ha : ∀ u v, P u → P v → P (polyAdd u v))
    (hs : ∀ u v, P u → P v → P (polySub u v))
    (post : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c post = some (f, cf))
    (hstart : ∀ a v, a ≤ S → memGet m a = some v → P v)
    (hcover : Covered P P S m c post) :
    ∀ a v, a ≤ S → memGet f a = some v → P v := by
  induction post generalizing m c with
  | nil =>
    have eq : m = f := congrArg Prod.fst (Option.some.inj hr)
    subst f
    exact hstart
  | cons i rest ih =>
    simp only [runOps] at hr
    cases step : stepInst m c i with
    | none => simp [step] at hr
    | some pair =>
      obtain ⟨next, cn⟩ := pair
      rw [step] at hr
      simp only [Covered, step] at hcover
      obtain ⟨hreads, hmul, hrest⟩ := hcover
      apply ih hr _ hrest
      intro a v hcheap hvalue
      by_cases hd : a = instDst i
      · subst a
        have hsrc : ∀ b w, b ∈ instSrcs i → memGet m b = some w → P w := by
          intro b w hb hw
          by_cases hb' : b ≤ S
          · exact hstart b w hb' hw
          · exact hreads b w hb (by omega) hw
        cases i with
        | copy d s =>
          obtain ⟨u, hu, rfl⟩ := stepInst_copy_inv step
          simp [instDst, memGet_memSet_eq] at hvalue
          subst v
          exact hsrc s u (by simp [instSrcs]) hu
        | add d s t =>
          obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_add_inv step
          simp [instDst, memGet_memSet_eq] at hvalue
          subst v
          exact ha u w (hsrc s u (by simp [instSrcs]) hu) (hsrc t w (by simp [instSrcs]) hw)
        | sub d s t =>
          obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_sub_inv step
          simp [instDst, memGet_memSet_eq] at hvalue
          subst v
          exact hs u w (hsrc s u (by simp [instSrcs]) hu) (hsrc t w (by simp [instSrcs]) hw)
        | mul d s t => exact hmul v hvalue
      · exact hstart a v hcheap (by rwa [stepInst_other_eq step hd] at hvalue)

/-- A nonzero residue in a cheap output certifies that the given annihilator
    cannot vanish on the full generator set of the suffix. -/
theorem residue_obstruction (modulus : Int) (weight : Monom → Int) (S : Nat)
    (post : List Inst) {m f : Mem} {c cf a : Nat} {v : Poly}
    (hr : runOps m c post = some (f, cf))
    (hstart : ∀ d u, d ≤ S → memGet m d = some u → residue modulus weight u = 0)
    (hcheap : a ≤ S) (hfinal : memGet f a = some v)
    (hnonzero : residue modulus weight v ≠ 0) :
    ¬ Covered (fun u => residue modulus weight u = 0)
      (fun u => residue modulus weight u = 0) S m c post := by
  intro hcover
  exact hnonzero (cheap_final _ S (residue_add_zero modulus weight)
    (residue_sub_zero modulus weight) post hr hstart hcover a v hcheap hfinal)

private theorem zero_read {P : Poly → Prop} {S : Nat} {m : Mem}
    {srcs : List Nat} (hz : readPredCount (fun u => ¬ P u) S m srcs = 0)
    {a : Nat} {v : Poly} (ha : a ∈ srcs) (hS : S < a) (hm : memGet m a = some v) :
    P v := by
  classical
  induction srcs with
  | nil => simp at ha
  | cons b rest ih =>
    unfold readPredCount at hz
    rw [sumList_cons] at hz
    obtain rfl | hrest := List.mem_cons.mp ha
    · apply Classical.byContradiction
      intro hp
      simp [hm, hS, hp, b2n] at hz
    · exact ih (Nat.eq_zero_of_add_eq_zero_left hz) hrest

private theorem covered_of_zero {P : Poly → Prop} {S : Nat}
    (post : List Inst) {m : Mem} {c : Nat}
    (hfresh : Covered (fun _ => True) P S m c post)
    (hz : traceCount (fun u => ¬ P u) S m post = 0) :
    Covered P P S m c post := by
  induction post generalizing m c with
  | nil => trivial
  | cons i rest ih =>
    simp only [Covered] at hfresh ⊢
    simp only [traceCount] at hz
    cases step : stepInst m c i with
    | none => simp [step] at hfresh
    | some pair =>
      obtain ⟨next, cn⟩ := pair
      obtain ⟨c0, step0⟩ := stepInst_zero_of_some step
      simp only [step0] at hz
      simp only [step] at hfresh ⊢
      exact ⟨fun _ _ => zero_read (Nat.eq_zero_of_add_eq_zero_right hz),
        hfresh.2.1, ih hfresh.2.2 (Nat.eq_zero_of_add_eq_zero_left hz)⟩

/-- If the cheap start and all fresh products vanish under an annihilator,
    any cheap final value that it detects forces an expensive read detected by it. -/
theorem residue_read_positive (modulus : Int) (weight : Monom → Int) (S : Nat)
    (post : List Inst) {m f : Mem} {c cf a : Nat} {v : Poly}
    (hr : runOps m c post = some (f, cf))
    (hstart : ∀ d u, d ≤ S → memGet m d = some u → residue modulus weight u = 0)
    (hfresh : Covered (fun _ => True) (fun u => residue modulus weight u = 0) S m c post)
    (hcheap : a ≤ S) (hfinal : memGet f a = some v)
    (hnonzero : residue modulus weight v ≠ 0) :
    0 < traceCount (fun u => residue modulus weight u ≠ 0) S m post := by
  apply Classical.byContradiction
  intro h
  exact residue_obstruction modulus weight S post hr hstart hcheap hfinal hnonzero
    (covered_of_zero post hfresh (Nat.eq_zero_of_not_pos h))

end Matmul4x4.Proofs.PrimeQuadraticCut
