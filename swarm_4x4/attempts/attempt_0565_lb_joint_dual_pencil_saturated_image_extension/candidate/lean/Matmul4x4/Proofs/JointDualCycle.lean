import Matmul4x4.Proofs.LeafCharacterInverses

namespace Matmul4x4.Proofs.JointDualCycle

private def dot (h : Nat → Bool) (m : Nat) : List Nat → Bool
  | [] => false
  | i :: rest => xor (h i && m.testBit i) (dot h m rest)

private theorem dot_xor (h : Nat → Bool) (a b : Nat) (xs : List Nat) :
    dot h (a ^^^ b) xs = xor (dot h a xs) (dot h b xs) := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    simp only [dot, Nat.testBit_xor, ih]
    cases h i <;> cases a.testBit i <;> cases b.testBit i <;>
      cases dot h a rest <;> cases dot h b rest <;> rfl

private theorem dot_zero (h : Nat → Bool) (xs : List Nat) : dot h 0 xs = false := by
  induction xs with
  | nil => rfl
  | cons i rest ih => simp [dot, ih]

private def edge (i j : Nat) : Nat :=
  match min i j, max i j with
  | 0,1 | 2,3 => 1
  | 1,2 => 12
  | 0,3 => 13
  | _,_ => 0

private def adj (s i j : Nat) : Bool := dot (edge i j |>.testBit) s (List.range 4)
private def inverseCode (s : Nat) : Nat :=
  #[0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8][s]?.getD 0

/-- These four coefficients reproduce the actual inverse columns of the target. -/
theorem inverse_columns : ∀ (s : Fin 16) (j : Fin 32),
    CharacterIntersection.inverseColumn s j =
      (if (inverseCode s.val).testBit 0 then CharacterIntersection.inverseColumn 1 j else 0) ^^^
      (if (inverseCode s.val).testBit 1 then CharacterIntersection.inverseColumn 9 j else 0) ^^^
      (if (inverseCode s.val).testBit 2 then CharacterIntersection.inverseColumn 13 j else 0) ^^^
      (if (inverseCode s.val).testBit 3 then CharacterIntersection.inverseColumn 15 j else 0) := by
  set_option maxRecDepth 20000 in decide +kernel

/-- Each coefficient addresses one alternating entry of one of four basis forms.
The mask represents the (i,j) entry of A_s H_s A_s on this isolated cycle. -/
def mask (s i j : Nat) : Nat := Id.run do
  let mut r := 0
  for x in List.range 4 do
    for y in List.range 4 do
      if x != y && adj s i x && adj s y j then
        let hi := max x y
        let ix := hi * (hi - 1) / 2 + min x y
        for k in List.range 4 do
          if (inverseCode s).testBit k then r := r ^^^ (1 <<< (6*k + ix))
  return r

def satisfies (h : Nat → Bool) (s i j : Nat) : Prop :=
  dot h (mask s i j) (List.range 24) = adj s i j

/-- Seven entries of the four saturated selectors 1, 4, 5 and 6 already
contradict a common inverse-form extension on the (1,12,1,13) cycle. -/
theorem no_extension (h : Nat → Bool)
    (e1 : satisfies h 1 1 2) (e2 : satisfies h 4 0 3)
    (e3 : satisfies h 5 0 1) (e4 : satisfies h 5 0 3)
    (e5 : satisfies h 5 1 2) (e6 : satisfies h 5 2 3)
    (e7 : satisfies h 6 0 3) : False := by
  unfold satisfies at *
  let coeff := mask 1 1 2 ^^^ mask 4 0 3 ^^^ mask 5 0 1 ^^^ mask 5 0 3 ^^^
    mask 5 1 2 ^^^ mask 5 2 3 ^^^ mask 6 0 3
  have cancels : coeff = 0 := by decide +kernel
  have odd : dot h coeff (List.range 24) = true := by
    dsimp only [coeff]
    simp only [dot_xor, e1, e2, e3, e4, e5, e6, e7]
    decide +kernel
  rw [cancels, dot_zero] at odd
  contradiction

#print axioms no_extension
#print axioms inverse_columns
end Matmul4x4.Proofs.JointDualCycle
