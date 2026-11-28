import Matmul4x4.Proofs.SchurMinimizers

namespace Matmul4x4.Proofs.SchurOuter
open SchurThree SchurRankOne SchurSelection SchurMinimizers
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

/-- The three-by-three binary outer product a bᵀ in row-major coding. -/
def outer (a b : V) : M := Fin.ofNat 512 ((if a.val.testBit 0 then b.val else 0) +
  8*(if a.val.testBit 1 then b.val else 0) + 64*(if a.val.testBit 2 then b.val else 0))

theorem outer_action : ∀ a b x : V, act (outer a b) x = if dot x a then b else 0 := by decide +kernel

theorem kernel_iff_outer : ∀ r : M, kernelSize r=4 ↔ ∃ a b : V, a≠0 ∧ b≠0 ∧ r=outer a b := by decide +kernel

theorem extremal_outer (w : Block) : actualCount w=4608 ↔
    ∃ a b : V, a≠0 ∧ b≠0 ∧ w=⟨false,0,0,outer a b⟩ := by
  rw [minimum_iff]
  constructor
  · rintro ⟨ha,hu,hv,hk⟩
    obtain ⟨a,b,h1,h2,eq⟩ := (kernel_iff_outer w.d).mp hk
    refine ⟨a,b,h1,h2,?_⟩
    cases w; simp_all
  · rintro ⟨a,b,h1,h2,eq⟩
    subst w
    exact ⟨rfl,rfl,rfl,(kernel_iff_outer _).mpr ⟨a,b,h1,h2,rfl⟩⟩

end Matmul4x4.Proofs.SchurOuter
