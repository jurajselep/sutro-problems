import Matmul4x4.Proofs.ParitySupport

namespace Matmul4x4.Proofs.SpreadTagRank

open Pigeonhole Algebra ParitySupport

set_option exponentiation.threshold 65536

private def assign : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, v => (if v n then 2^n else 0) + assign n v

private theorem assign_lt (n : Nat) (v : Nat → Bool) : assign n v < 2^n := by
  induction n with
  | zero => simp [assign]
  | succ n ih => simp only [assign, Nat.pow_succ]; split <;> omega

private def join (w hi lo : Nat) := 2^w * hi + lo % 2^w

private def variableMask : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, j =>
    if j = n then join (2^n) (2^(2^n)-1) 0
    else let m := variableMask n j; join (2^n) m m

private theorem variable_bit {n j : Nat} (hj : j < n) (v : Nat → Bool) :
    (variableMask n j).testBit (assign n v) = v j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hl := assign_lt n v
    have modlt (a : Nat) : a % 2^(2^n) < 2^(2^n) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hn : ¬ 2^n + assign n v < 2^n := by omega
    by_cases he : j = n
    · subst j
      cases hv : v n <;> simp [variableMask, join, assign, hv, Nat.testBit_two_pow_mul, Nat.not_le_of_lt hl, hl]
    · have h := ih (by omega)
      cases hv : v n <;> simp [variableMask, join, he, assign, hv, Nat.testBit_two_pow_mul_add _ (modlt _), hl, h, hn]

private def entryNat (t : Coeff) (n : Nat) : Bool :=
  t (Fin.ofNat 4 (n / 4)) (Fin.ofNat 4 n)

private def index (t : Coeff) := assign 16 (entryNat t)
private def atIndex (k : Nat) : Coeff := fun i j => (variableMask 16 (4*i.val+j.val)).testBit k

private theorem at_index (t : Coeff) : atIndex (index t) = t := by
  funext i j
  have hi := i.isLt
  have hj := j.isLt
  unfold atIndex index
  rw [variable_bit (by omega)]
  unfold entryNat
  congr 1 <;> apply Fin.ext <;> simp [Fin.ofNat] <;> omega

private def union {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldr (fun x acc => f x ||| acc) 0

private theorem union_bit {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    (union xs f).testBit k = true ↔ ∃ x ∈ xs, (f x).testBit k = true := by
  induction xs with
  | nil => simp [union]
  | cons a xs ih =>
    change ((f a ||| union xs f).testBit k = true) ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp [List.mem_cons, or_and_right, exists_or]


private def allMasks {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldr (fun x acc => f x &&& acc) (2^65536-1)

private theorem all_bit {α : Type} (xs : List α) (f : α → Nat) {k : Nat} (hk : k < 65536) :
    (allMasks xs f).testBit k = true ↔ ∀ x ∈ xs, (f x).testBit k = true := by
  induction xs with
  | nil => simp only [allMasks, List.foldr_nil, Nat.testBit_two_pow_sub_one, hk, decide_true, List.not_mem_nil, false_implies, implies_true]
  | cons a xs ih => simpa [allMasks] using (and_congr_right (fun _ : (f a).testBit k = true => ih))

private def dotMask (m : Coeff) : Nat :=
  (finList 16).foldr (fun i acc =>
    if entryNat m i.val then variableMask 16 i.val ^^^ acc else acc) 0

private theorem dot_bit (m : Coeff) (k : Nat) :
    (dotMask m).testBit k = selected m (atIndex k) := by
  unfold dotMask selected
  generalize finList 16 = xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldr_cons]
    have hdiv : 4 * (a.val / 4) + a.val % 4 = a.val := by omega
    change Nat.testBit (if entryNat m a.val then _ else _) k =
      bxor (m ⟨a.val/4,by omega⟩ ⟨a.val%4,by omega⟩ && _) _
    have he : entryNat m a.val = m ⟨a.val/4,by omega⟩ ⟨a.val%4,by omega⟩ := by
      unfold entryNat; congr 1 <;> apply Fin.ext <;> simp [Fin.ofNat] <;> omega
    rw [← he]
    cases h : entryNat m a.val <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and,
      Bool.true_and, Nat.testBit_xor, false_bxor, ih]
    change _ = bxor ((variableMask 16 (4*(a.val/4)+a.val%4)).testBit k) _
    rw [hdiv]
    cases (variableMask 16 a.val).testBit k <;> cases (xs.foldr _ false) <;> rfl

private def matrixOf (a : Nat) : Coeff := fun i j => a.testBit (4*i.val+j.val)
private def outer (a b : Nat) : Coeff := fun i j => a.testBit i.val && b.testBit j.val

/-- A full tag is the outer product of two nonzero binary four-vectors. -/
def RankOne (t : Coeff) : Prop := ∃ a ∈ List.range' 1 15, ∃ b ∈ List.range' 1 15, t = outer a b

private def rankOneMask := union (List.range' 1 15) fun a =>
  union (List.range' 1 15) fun b => 2^(index (outer a b))

private def witnesses : List (Nat × Nat) := [(4680, 4680), (4681, 37448), (4682, 21064), (4683, 53832), (4684, 12872), (4685, 45640), (4686, 29256), (4687, 62024), (4696, 6728), (4712, 5704), (4728, 7752), (4758, 42312), (4773, 26952), (4743, 11592), (4788, 57672), (4824, 6984), (4840, 5960), (4698, 23112), (4713, 38472), (4697, 39496), (4805, 47432), (4856, 8008), (4764, 43848), (4799, 58184), (4767, 42824), (4718, 13896), (4719, 46664), (4729, 40520), (4734, 48712), (4750, 10056), (4936, 4808), (5176, 5288), (5416, 7208), (5883, 58232), (6723, 53912), (6069, 63832), (6388, 16888), (6606, 52792), (8090, 44472), (7892, 45544), (7259, 60024), (5722, 64232), (6994, 55832), (7670, 46952), (6347, 18136), (5081, 37832), (5113, 40904), (6045, 41976), (8008, 4856), (5623, 15448), (5039, 60360), (5868, 26424), (5164, 21544), (6116, 57816), (4781, 28488)]

private def translateMask (a : Nat) :=
  union (finList 16) fun f => dotMask (matMul4 (matrixOf a) (f16Mat f))

private def invertibleCheck (p : Nat × Nat) : Bool :=
  (finList 4).all fun i => (finList 4).all fun j =>
    (matMul4 (matrixOf p.1) (matrixOf p.2) i j == idMat4 i j) &&
    (matMul4 (matrixOf p.2) (matrixOf p.1) i j == idMat4 i j)

set_option maxRecDepth 100000 in
private theorem witnesses_valid : witnesses.all invertibleCheck = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem classification : allMasks witnesses (fun p => translateMask p.1) = rankOneMask := by decide

/-- Nonzero restriction to every invertible left translate of the pinned GF(16)
spread forces rank one. The finite certificate needs only 55 such translates. -/
theorem rankOne_of_translates (t : Coeff)
    (h : ∀ L K : Coeff, (∀ i j, matMul4 L K i j = idMat4 i j) →
      (∀ i j, matMul4 K L i j = idMat4 i j) →
      ∃ f : Fin 16, selected (matMul4 L (f16Mat f)) t = true) : RankOne t := by
  have hk : index t < 65536 := assign_lt 16 _
  have hit : (allMasks witnesses (fun p => translateMask p.1)).testBit (index t) = true := by
    apply (all_bit _ _ hk).2
    intro p hp
    have hpair := List.all_eq_true.mp witnesses_valid p hp
    have inv (i j : Fin 4) := Bool.and_eq_true_iff.mp
      (forall_fin_of_all _ (forall_fin_of_all _ hpair i) j)
    obtain ⟨f, hf⟩ := h _ _ (fun i j => eq_of_beq (inv i j).1) (fun i j => eq_of_beq (inv i j).2)
    exact (union_bit _ _ _).2 ⟨f, mem_finList f, by simpa [dot_bit, at_index] using hf⟩
  rw [classification] at hit
  obtain ⟨a,ha,hb⟩ := (union_bit _ _ _).1 hit
  obtain ⟨b,hb,he⟩ := (union_bit _ _ _).1 hb
  have hi : index (outer a b) = index t := of_decide_eq_true (by simpa only [Nat.testBit_two_pow] using he)
  exact ⟨a,ha,b,hb, by simpa only [at_index] using congrArg atIndex hi.symm⟩

end Matmul4x4.Proofs.SpreadTagRank
