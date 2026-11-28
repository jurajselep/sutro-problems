import Matmul4x4.Proofs.SaturatedIncidence
import Matmul4x4.Proofs.JointDualCycle

namespace Matmul4x4.Proofs.SharedEndpointLabels
open Pigeonhole Algebra CharacterRows CharacterIntersection SharedImageLeaf TaggedAdjacency

/-- The inverse pairing of the two physical operands at a selector. -/
def pairing (f : Fin 16) (u v : LinVec) : Bool :=
  InverseLeaf.pairing v (applyForm (invForm f) u)

private theorem inverse_symmetric : ∀ (f : Fin 16) (i j : Fin 32),
    invForm f i j = invForm f j i := by
  set_option maxRecDepth 20000 in decide +kernel

theorem pairing_symm (f : Fin 16) (u v : LinVec) : pairing f u v = pairing f v u := by
  change dot v (act (invForm f) u) = dot u (act (invForm f) v)
  rw [dot_act]
  have ht : transpose (invForm f) = invForm f := by
    funext i j
    exact inverse_symmetric f j i
  rw [ht]
  unfold dot
  apply parity_congr
  intro i _
  exact Bool.and_comm _ _

private def pack (a b c d : Bool) : Fin 16 :=
  ⟨a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat, by
    cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

/-- Label coordinates are the pairings at the four fixed basis selectors. -/
def label (u v : LinVec) : Fin 16 :=
  pack (pairing 1 u v) (pairing 9 u v) (pairing 13 u v) (pairing 15 u v)

def inverseSelector (f : Fin 16) : Fin 16 :=
  ⟨JointDualCycle.inverseCode f.val, by
    have h : ∀ s : Fin 16, JointDualCycle.inverseCode s.val < 16 := by decide
    exact h f⟩

private def combine (f : Fin 16) (a b c d : Bool) : Bool :=
  bxor (bxor ((JointDualCycle.inverseCode f.val).testBit 0 && a)
             ((JointDualCycle.inverseCode f.val).testBit 1 && b))
       (bxor ((JointDualCycle.inverseCode f.val).testBit 2 && c)
             ((JointDualCycle.inverseCode f.val).testBit 3 && d))

private theorem combine_char : ∀ f a b c d,
    combine f a b c d = charBit (inverseSelector f) (pack a b c d) := by decide

private theorem combine_xor (f : Fin 16) (a b c d e g h i : Bool) :
    bxor (combine f a b c d) (combine f e g h i) =
      combine f (bxor a e) (bxor b g) (bxor c h) (bxor d i) := by
  unfold combine
  generalize (JointDualCycle.inverseCode f.val).testBit 0 = x
  generalize (JointDualCycle.inverseCode f.val).testBit 1 = y
  generalize (JointDualCycle.inverseCode f.val).testBit 2 = z
  generalize (JointDualCycle.inverseCode f.val).testBit 3 = w
  revert x y z w a b c d e g h i
  decide

private theorem combine_and (f : Fin 16) (v a b c d : Bool) :
    (v && combine f a b c d) =
      combine f (v && a) (v && b) (v && c) (v && d) := by
  cases v
  · simp [combine, false_bxor]
  · simp

private theorem combine_parity {α : Type} (xs : List α) (f : Fin 16)
    (a b c d : α → Bool) :
    parity xs (fun x => combine f (a x) (b x) (c x) (d x)) =
      combine f (parity xs a) (parity xs b) (parity xs c) (parity xs d) := by
  induction xs with
  | nil => simp [combine, false_bxor]
  | cons x xs ih => simp only [parity_cons, ih, combine_xor]

private theorem inverse_entry (f : Fin 16) (i j : Fin 32) :
    invForm f i j = combine f (invForm 1 i j) (invForm 9 i j)
      (invForm 13 i j) (invForm 15 i j) := by
  have h := congrArg (fun n : Nat => n.testBit i.val) (JointDualCycle.inverse_columns f j)
  have test (b : Bool) (n : Nat) :
      (if b then n else 0).testBit i.val = (b && n.testBit i.val) := by
    cases b <;> simp
  have xor_eq (a b : Bool) : bxor a b = (a ^^ b) := by
    cases a <;> cases b <;> rfl
  simpa only [Nat.testBit_xor, test, combine, xor_eq, Bool.xor_assoc, invForm, inverseColumn] using h

/-- The same four bits give the inverse pairing for every selector. -/
theorem pairing_label (f : Fin 16) (u v : LinVec) :
    pairing f u v = charBit (inverseSelector f) (label u v) := by
  rw [label, ← combine_char]
  unfold pairing InverseLeaf.pairing applyForm
  calc
    _ = parity (finList 32) (fun i => combine f
          (v i && parity (finList 32) (fun j => invForm 1 i j && u j))
          (v i && parity (finList 32) (fun j => invForm 9 i j && u j))
          (v i && parity (finList 32) (fun j => invForm 13 i j && u j))
          (v i && parity (finList 32) (fun j => invForm 15 i j && u j))) := by
      apply parity_congr
      intro i _
      rw [← combine_and, ← combine_parity]
      congr 1
      apply parity_congr
      intro j _
      rw [inverse_entry, Bool.and_comm _ (u j), combine_and]
      simp only [Bool.and_comm (u j)]
    _ = _ := combine_parity _ _ _ _ _ _

theorem label_symm (u v : LinVec) : label u v = label v u := by
  unfold label
  congr 1 <;> apply pairing_symm

def matching (f : Fin 16) (r : Row) : Bool :=
  charBit f r.tag && charBit (inverseSelector f) (label r.u r.v)

/-- Each row supplies two ends. Parallel products retain all their occurrences. -/
def ends (rs : List Row) : List (LinVec × Row) :=
  rs.map (fun r => (r.u,r)) ++ rs.map (fun r => (r.v,r))

theorem parity_append {α : Type} (xs ys : List α) (p : α → Bool) :
    parity (xs ++ ys) p = bxor (parity xs p) (parity ys p) := by
  induction xs with
  | nil => simp [false_bxor]
  | cons x xs ih => simp only [List.cons_append, parity_cons, ih, bxor_assoc]

theorem parity_map {α β : Type} (xs : List α) (g : α → β) (p : β → Bool) :
    parity (xs.map g) p = parity xs (fun x => p (g x)) := by
  induction xs <;> simp [*]

theorem ends_fold (rs : List Row) (p : LinVec × Row → Bool) :
    parity (ends rs) p = parity rs (fun r => bxor (p (r.u,r)) (p (r.v,r))) := by
  simp only [ends, parity_append, parity_map, parity_xor]

/-- A loop's two equal contributions cancel in parity, with both ends still present. -/
theorem loop_parity (r : Row) (rs : List Row) (p : LinVec × Row → Bool) (h : r.u = r.v) :
    parity (ends (r :: rs)) p = parity (ends rs) p := by
  simp only [ends_fold, parity_cons, h, bxor_self, false_bxor]

/-- Duplicate products contribute twice, even when their two ends are distinct. -/
theorem duplicate_parity (r : Row) (rs : List Row) (p : LinVec × Row → Bool) :
    parity (ends (r :: r :: rs)) p = parity (ends rs) p := by
  simp only [ends_fold, parity_cons, ← bxor_assoc, bxor_self, false_bxor]

/-- Every weight depending only on the product cancels over all its ends. -/
theorem total_end_parity (rs : List Row) (p : Row → Bool) :
    parity (ends rs) (fun e => p e.2) = false := by
  rw [ends_fold]
  simp only [bxor_self, parity_false]

variable [DecidableEq LinVec]

private theorem unit_direction (ks : List LinVec) (x : LinVec) (hx : x ∈ ks) :
    act (directions ks) (unit (index ks x hx)) = x :=
  recover_direction ks x hx

private theorem opposite_fold (ks : List LinVec) (v x : LinVec) (hv : v ∈ ks) (f : Fin 16) :
    parity (finList ks.length) (fun j =>
      position ks v j && act (transpose (directions ks)) (applyForm (invForm f) x) j) =
      pairing f x v := by
  change dot (position ks v) (act (transpose (directions ks)) _) = _
  rw [dot_act]
  change dot (act (directions ks) (position ks v)) _ = _
  rw [recover_direction ks v hv]
  rfl

private theorem diagonal_expansion (rs : List Row) (ks : List LinVec)
    (f : Fin 16) (x : LinVec) (hx : x ∈ ks)
    (cover : ∀ r ∈ rs, charBit f r.tag = true → r.u ∈ ks ∧ r.v ∈ ks) :
    act (adjacency ks f rs) (act (transpose (directions ks))
      (applyForm (invForm f) (act (directions ks) (unit (index ks x hx))))) (index ks x hx) =
      parity (ends rs) (fun e => decide (e.1=x) && matching f e.2) := by
  rw [unit_direction]
  simp only [act, adjacency_entry]
  simp only [← parity_and]
  rw [parity_swap]
  rw [ends_fold]
  apply parity_congr
  intro r hr
  let z := act (transpose (directions ks)) (applyForm (invForm f) x)
  change parity (finList ks.length) (fun j =>
      (charBit f r.tag && bxor (position ks r.u (index ks x hx) && position ks r.v j)
        (position ks r.v (index ks x hx) && position ks r.u j)) && z j) = _
  cases lit : charBit f r.tag with
  | false => simp [matching, lit, false_bxor]
  | true =>
    obtain ⟨hu,hv⟩ := cover r hr lit
    simp only [Bool.true_and, position_index, bxor_and_distrib_right,
      parity_xor, Bool.and_assoc]
    simp only [Bool.and_comm (decide (r.u=x)), Bool.and_comm (decide (r.v=x)),
      parity_and, z, opposite_fold ks r.v x hv f, opposite_fold ks r.u x hu f]
    simp only [matching, lit, Bool.true_and, ← pairing_label]
    congr 1
    · by_cases eq : r.u=x <;> simp [eq]
    · by_cases eq : r.v=x
      · simpa [eq] using pairing_symm f x r.u
      · simp [eq]

/-- Saturation forces odd matching parity at each occupied physical direction. -/
theorem occupied_parity (rs : List Row) (ks : List LinVec)
    (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks)
    (forms : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (f : Fin 16) (hf : 0 < f.val) (hsize : (active rs f ks).length = 32)
    (x : LinVec) (hx : x ∈ active rs f ks) :
    parity (ends rs) (fun e => decide (e.1=x) && matching f e.2) = true :=
  (diagonal_expansion rs _ f x hx (active_cover rs f ks cover)).symm.trans
    (SaturatedIncidence.diagonal rs ks cover forms f hf hsize (index _ x hx))

#print axioms pairing_label
#print axioms occupied_parity
end Matmul4x4.Proofs.SharedEndpointLabels
