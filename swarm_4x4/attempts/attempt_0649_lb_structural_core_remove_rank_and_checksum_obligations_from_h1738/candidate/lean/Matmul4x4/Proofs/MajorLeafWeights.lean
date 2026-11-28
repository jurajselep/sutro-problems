import Matmul4x4.Proofs.MajorLeafCatalogue

namespace Matmul4x4.Proofs.MajorLeafWeights
open MajorLeafTables MajorLeafCatalogue CharacterRows Pigeonhole
abbrev F := Fin 16
set_option maxRecDepth 8192

private theorem nib : ∀ k : F, pop4 k.val = (k.val.testBit 0).toNat +
    (k.val.testBit 1).toNat + (k.val.testBit 2).toNat + (k.val.testBit 3).toNat := by decide
private theorem nib_spec (n : Nat) : pop4 n = (n.testBit 0).toNat +
    (n.testBit 1).toNat + (n.testBit 2).toNat + (n.testBit 3).toNat := by
  exact (show pop4 n = pop4 (n % 16) by simp [pop4]).trans (by
    have hs := nib ⟨n % 16,Nat.mod_lt _ (by decide)⟩
    change pop4 (n%16) = _ at hs
    simp only [show (16:Nat)=2^4 by decide,Nat.testBit_mod_two_pow] at hs
    exact hs)

/-- Population count equals a sum over the actual sixteen binary characters. -/
theorem pop_spec (n : Nat) : pop n = sumList (fun f : F => (n.testBit f.val).toNat) points := by
  simp only [pop,nib_spec,Nat.testBit_shiftRight,points,sumList_cons,sumList_nil,Fin.isValue]
  change ((n.testBit 0).toNat + (n.testBit 1).toNat + (n.testBit 2).toNat + (n.testBit 3).toNat) + ((n.testBit 4).toNat + (n.testBit 5).toNat + (n.testBit 6).toNat + (n.testBit 7).toNat) + ((n.testBit 8).toNat + (n.testBit 9).toNat + (n.testBit 10).toNat + (n.testBit 11).toNat) + ((n.testBit 12).toNat + (n.testBit 13).toNat + (n.testBit 14).toNat + (n.testBit 15).toNat) = (n.testBit 0).toNat + ((n.testBit 1).toNat + ((n.testBit 2).toNat + ((n.testBit 3).toNat + ((n.testBit 4).toNat + ((n.testBit 5).toNat + ((n.testBit 6).toNat + ((n.testBit 7).toNat + ((n.testBit 8).toNat + ((n.testBit 9).toNat + ((n.testBit 10).toNat + ((n.testBit 11).toNat + ((n.testBit 12).toNat + ((n.testBit 13).toNat + ((n.testBit 14).toNat + ((n.testBit 15).toNat + (0))))))))))))))))
  omega

private theorem swap {α β} (xs : List α) (ys : List β) (g : α → β → Nat) :
    sumList (fun y => sumList (fun x => g x y) xs) ys = sumList (fun x => sumList (g x) ys) xs := by
  induction xs with
  | nil => simp [sumList_const]
  | cons x xs ih => simp only [sumList_cons, sumList_add, ih]

def leafAt (f : F) (t : F) := (charBit f t).toNat
def pairAt (f : F) (tu : F × F) := (charBit f tu.1 || charBit f tu.2).toNat

private theorem mul_sum {α} (k : Nat) (a : List α) (g : α → Nat) :
    k * sumList g a = sumList (fun x => k*g x) a := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [Nat.mul_add,ih]

private theorem bool_product (a b : Bool) : (a && b).toNat = a.toNat*b.toNat := by cases a <;> cases b <;> decide

/-- The weighted rank demand can be added over a shared list of degree-one
and degree-two vertices, including repeated and zero tags. -/
theorem weighted_count (cut : Nat) (leaves : List F) (pairs : List (F×F))
    (rank : ∀ f : F, cut.testBit f.val = true →
      32 ≤ sumList (leafAt f) leaves + sumList (pairAt f) pairs)
    (leaf : ∀ t ∈ leaves, pop (cut &&& seen t) ≤ 4)
    (pair : ∀ t u : F, pop (cut &&& (seen t ||| seen u)) ≤ 9) :
    32*pop cut ≤ 4*leaves.length + 9*pairs.length := by
  have lc (t : F) : sumList (fun f : F => (cut.testBit f.val).toNat*leafAt f t) points =
      pop (cut &&& seen t) := by simp only [pop_spec,Nat.testBit_and,seen_spec,bool_product,leafAt]
  have pc (tu : F×F) : sumList (fun f : F => (cut.testBit f.val).toNat*pairAt f tu) points =
      pop (cut &&& (seen tu.1 ||| seen tu.2)) := by
    simp only [pop_spec,Nat.testBit_and,Nat.testBit_or,seen_spec,bool_product,pairAt]
  rw [pop_spec,mul_sum]
  have ineq := sumList_le (fun f : F => 32*(cut.testBit f.val).toNat)
    (fun f : F => (cut.testBit f.val).toNat*(sumList (leafAt f) leaves + sumList (pairAt f) pairs)) points (by
      intro f _
      cases h : cut.testBit f.val <;> simp [h,rank f])
  simp only [Nat.mul_add,mul_sum,sumList_add] at ineq
  rw [swap leaves points,swap pairs points] at ineq
  simp only [lc,pc] at ineq
  have l := sumList_le _ (fun _ => 4) leaves leaf
  have p := sumList_le (fun tu : F×F => pop (cut &&& (seen tu.1 ||| seen tu.2))) (fun _ => 9) pairs (fun tu _ => pair tu.1 tu.2)
  rw [sumList_const] at l p
  omega

end Matmul4x4.Proofs.MajorLeafWeights
