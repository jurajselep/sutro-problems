import Matmul4x4.Proofs.CharacterRows

namespace Matmul4x4.Proofs.SaturationPathRank

/-- Interior equations for the kernel of a weighted path. Weight `w i`
    joins vertices `i` and `i+1`. -/
def Interior (scale : Fin 16 → Fin 16 → Fin 16) (n : Nat)
    (w x : Nat → Fin 16) : Prop :=
  ∀ i, i + 2 < n → scale (w i) (x i) = scale (w (i + 1)) (x (i + 2))

variable (scale : Fin 16 → Fin 16 → Fin 16)
variable (cancel : ∀ a b c, a ≠ 0 → scale a b = scale a c → b = c)
include cancel

/-- Two initial coordinates determine a homogeneous solution along the
    whole path, or along a cycle after dropping its two closing equations. -/
theorem interior_agreement (n : Nat) (w x y : Nat → Fin 16)
    (hw : ∀ i, i + 1 < n → w i ≠ 0)
    (hx : Interior scale n w x) (hy : Interior scale n w y)
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    ∀ i, i < n → x i = y i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | k + 2 =>
      apply cancel (w (k+1)) _ _ (hw (k+1) (by omega))
      rw [← hx k hi, ← hy k hi, ih k (by omega) (by omega)]

/-- Nonzero weights make the homogeneous solution on an even path trivial.
    Starting from the two endpoint equations propagates zero along both
    parities, in opposite directions. -/
theorem even_path_kernel (n : Nat) (w x : Nat → Fin 16)
    (hn : 2 ≤ n) (heven : n % 2 = 0)
    (hw : ∀ i, i + 1 < n → w i ≠ 0)
    (hx : Interior scale n w x)
    (left : scale (w 0) (x 1) = scale (w 0) 0)
    (right : scale (w (n-2)) (x (n-2)) = scale (w (n-2)) 0)
    (zero : ∀ a, scale a 0 = 0) :
    ∀ i, i < n → x i = 0 := by
  have hodd : ∀ k, 2*k+1 < n → x (2*k+1) = 0 := by
    intro k
    induction k with
    | zero => intro _; exact cancel _ _ _ (hw 0 (by omega)) left
    | succ k ih =>
      intro hk
      have h := hx (2*k+1) (by omega)
      have hi := ih (by omega)
      rw [hi, zero] at h
      have he : 2*(k+1)+1 = 2*k+1+2 := by omega
      rw [he]
      exact cancel _ _ _ (hw (2*k+1+1) (by omega)) (h.symm.trans (zero _).symm)
  have heven' : ∀ k, 2*k+2 ≤ n → x (n-2*k-2) = 0 := by
    intro k
    induction k with
    | zero => intro _; exact cancel _ _ _ (hw (n-2) (by omega)) right
    | succ k ih =>
      intro hk
      let i := n-2*(k+1)-2
      have hi : i + 2 = n-2*k-2 := by dsimp [i]; omega
      have h := hx i (by omega)
      rw [hi, ih (by omega), zero] at h
      exact cancel _ _ _ (hw i (by omega)) (h.trans (zero _).symm)
  intro i hi
  by_cases h : i % 2 = 0
  · have hk := heven' ((n-i-2)/2) (by omega)
    have he : n-2*((n-i-2)/2)-2 = i := by omega
    rwa [he] at hk
  · have hk := hodd (i/2) (by omega)
    have he : 2*(i/2)+1 = i := by omega
    rwa [he] at hk

end Matmul4x4.Proofs.SaturationPathRank
