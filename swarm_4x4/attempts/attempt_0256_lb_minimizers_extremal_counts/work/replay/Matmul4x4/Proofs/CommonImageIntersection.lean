import Matmul4x4.Proofs.LeafCharacterInverses

namespace Matmul4x4.Proofs.CommonImageIntersection
open Pigeonhole CharacterRows

/-- If the compression is injective on the adjacency image, the lift
through the compressed inverse fixes every vector in that image. -/
theorem fixes_image {V W : Type} (A : V → V) (X : V → W) (Y : W → V)
    (injectiveImage : ∀ u v, X (A u) = X (A v) → A u = A v)
    (right : ∀ w, X (A (Y w)) = w) (v : V) :
    A (Y (X (A v))) = A v :=
  injectiveImage _ _ (right _)

/-- The pullback of the compressed inverse restricts to the form induced
by A on its image. This applies to arbitrary image vectors across all
characters, even if neither vector is a coordinate vector at a leaf. -/
theorem pairing_on_image {V W : Type} (dotV : V → V → Bool) (dotW : W → W → Bool)
    (A : V → V) (X : V → W) (Xt : W → V) (inverse : W → W)
    (adjoint : ∀ v w, dotW (X v) w = dotV v (Xt w))
    (symmetric : ∀ u v, dotV (A u) v = dotV u (A v))
    (injectiveImage : ∀ u v, X (A u) = X (A v) → A u = A v)
    (right : ∀ w, X (A (Xt (inverse w))) = w) (u v : V) :
    dotW (X (A u)) (inverse (X (A v))) = dotV u (A v) := by
  rw [adjoint, symmetric, fixes_image A X (fun w => Xt (inverse w)) injectiveImage right]

/-- When the active blocks are counted separately, invertible blocks supply
no failures. A singular block spends at least one nullity unit, and its
leaves cost at most two plus its branch excess. -/
theorem block_budget {C : Type} (cs : List C) (failure nullity branch : C → Nat)
    (nonsingular : ∀ c ∈ cs, nullity c = 0 → failure c = 0)
    (leafBound : ∀ c ∈ cs, failure c ≤ 2 + branch c) :
    sumList failure cs ≤ 2 * sumList nullity cs + sumList branch cs := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have rest := ih (fun b h => nonsingular b (List.Mem.tail _ h))
      (fun b h => leafBound b (List.Mem.tail _ h))
    have top : failure c ≤ 2 * nullity c + branch c := by
      by_cases h : nullity c = 0
      · rw [nonsingular c (List.Mem.head _) h]
        exact Nat.zero_le _
      · have := leafBound c (List.Mem.head _)
        omega
    simp only [sumList_cons] at *
    omega

abbrev F := Fin 16

def tagXor (t u : F) : F := Fin.ofNat 16 (t.val ^^^ u.val)

theorem pair_indicator : ∀ (f t u : F),
    2 * b2n (charBit f t || charBit f u) =
      b2n (charBit f t) + b2n (charBit f u) + b2n (charBit f (tagXor t u)) := by decide

/-- On a cut where every single tag sees at most four characters, any
degree-two star sees at most six. The third tag in the identity is XOR. -/
theorem pair_cut (cut : List F)
    (cap : ∀ t : F, sumList (fun f => b2n (charBit f t)) cut ≤ 4)
    (t u : F) :
    sumList (fun f => b2n (charBit f t || charBit f u)) cut ≤ 6 := by
  have equality :
      2 * sumList (fun f => b2n (charBit f t || charBit f u)) cut =
      sumList (fun f => b2n (charBit f t)) cut +
      sumList (fun f => b2n (charBit f u)) cut +
      sumList (fun f => b2n (charBit f (tagXor t u))) cut := by
    clear cap
    induction cut with
    | nil => rfl
    | cons f fs ih =>
      simp only [sumList_cons]
      have point := pair_indicator f t u
      omega
  have ht := cap t
  have hu := cap u
  have hx := cap (tagXor t u)
  omega

end Matmul4x4.Proofs.CommonImageIntersection
