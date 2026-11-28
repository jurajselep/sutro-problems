import Matmul4x4.Proofs.TwoFinalCuts

section
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.FiveFamilyCounts
def Family (p c vertices : Nat) : Prop := (p=36 ∧ c=0 ∧ vertices=50) ∨ (p=36 ∧ c=1 ∧ vertices=51) ∨ (p=37 ∧ c=2 ∧ vertices=50) ∨ (p=38 ∧ c=2 ∧ vertices=48) ∨ (p=40 ∧ c=2 ∧ vertices=43)
def FamilyInt (p c vertices : Int) : Prop := (p=36 ∧ c=0 ∧ vertices=50) ∨ (p=36 ∧ c=1 ∧ vertices=51) ∨ (p=37 ∧ c=2 ∧ vertices=50) ∨ (p=38 ∧ c=2 ∧ vertices=48) ∨ (p=40 ∧ c=2 ∧ vertices=43)
end Matmul4x4.Proofs.FiveFamilyCounts
end

section
set_option maxHeartbeats 4000000
namespace Matmul4x4.Proofs.FiveFamilyCuts
open FiveFamilyCounts

/-- All scalar inputs are counts on a single physical endpoint multigraph. -/
structure Counts (P c D N B Z H U F : Nat) : Prop where
  incidence : D+N+B=2*P
  frequent : 2*c≤B
  visibility : 480+2*H+U+2*B+c+8*Z≤4*D+8*P
  failures : F≤(2+B)*U
  tight : 480+2*H+U+2*B+c+8*Z=4*D+8*P → 0<U → F+c*(U-1)≤(2+B)*U
  leaves : (D-N-Z)*(2-H)≤F
  two : H=2 → 7*32≤7*N+4*F
  three : H=3 → 32≤N+F
  four : H=4 → U=0 → B=0 → 32≤N ∨ 320≤4*(D-N)+9*N

private theorem case36_0 (N B Z H U F : Nat)
    (h : Counts 36 0 50 N B Z H U F) : False := by
  obtain ⟨inc, freq, vis, fail, sat, leaf, two, three, four⟩ := h
  have hcases : H=0 ∨ H=1 ∨ H=2 ∨ H=3 ∨ H=4 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 ∨ U=4 ∨ U=5 ∨ U=6 ∨ U=7 ∨ U=8 := by omega
    rcases ucases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 ∨ U=4 ∨ U=5 ∨ U=6 := by omega
    rcases ucases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 ∨ U=4 := by omega
    have cut := two rfl
    rcases ucases with rfl|rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 ∨ U=2 := by omega
    have cut := three rfl
    rcases ucases with rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 := by omega
    have cut := four rfl (by omega) (by omega)
    rcases ucases with rfl
    omega

private theorem case36_1 (N B Z H U F : Nat)
    (h : Counts 36 1 51 N B Z H U F) : False := by
  obtain ⟨inc, freq, vis, fail, sat, leaf, two, three, four⟩ := h
  have hcases : H=0 ∨ H=1 ∨ H=2 ∨ H=3 := by omega
  rcases hcases with rfl|rfl|rfl|rfl
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 ∨ U=4 ∨ U=5 ∨ U=6 ∨ U=7 := by omega
    rcases ucases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 ∨ U=4 ∨ U=5 := by omega
    rcases ucases with rfl|rfl|rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 := by omega
    have cut := two rfl
    rcases ucases with rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 := by omega
    have cut := three rfl
    rcases ucases with rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)

private theorem case37_2 (N B Z H U F : Nat)
    (h : Counts 37 2 50 N B Z H U F) : False := by
  obtain ⟨inc, freq, vis, fail, sat, leaf, two, three, four⟩ := h
  have hcases : H=0 ∨ H=1 ∨ H=2 ∨ H=3 := by omega
  rcases hcases with rfl|rfl|rfl|rfl
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 ∨ U=4 ∨ U=5 ∨ U=6 := by omega
    rcases ucases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 ∨ U=4 := by omega
    rcases ucases with rfl|rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 ∨ U=2 := by omega
    have cut := two rfl
    rcases ucases with rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 := by omega
    have cut := three rfl
    rcases ucases with rfl
    omega

private theorem case38_2 (N B Z H U F : Nat)
    (h : Counts 38 2 48 N B Z H U F) : False := by
  obtain ⟨inc, freq, vis, fail, sat, leaf, two, three, four⟩ := h
  have hcases : H=0 ∨ H=1 ∨ H=2 ∨ H=3 := by omega
  rcases hcases with rfl|rfl|rfl|rfl
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 ∨ U=4 ∨ U=5 ∨ U=6 := by omega
    rcases ucases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 ∨ U=4 := by omega
    rcases ucases with rfl|rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 ∨ U=2 := by omega
    have cut := two rfl
    rcases ucases with rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 := by omega
    have cut := three rfl
    rcases ucases with rfl
    omega

private theorem case40_2 (N B Z H U F : Nat)
    (h : Counts 40 2 43 N B Z H U F) : False := by
  obtain ⟨inc, freq, vis, fail, sat, leaf, two, three, four⟩ := h
  have hcases : H=0 ∨ H=1 := by omega
  rcases hcases with rfl|rfl
  · have ucases : U=0 ∨ U=1 ∨ U=2 := by omega
    rcases ucases with rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 := by omega
    rcases ucases with rfl
    omega

theorem impossible (P c D N B Z H U F : Nat) (fam : Family P c D)
    (h : Counts P c D N B Z H U F) : False := by
  rcases fam with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals first | exact case36_0 _ _ _ _ _ _ h | exact case36_1 _ _ _ _ _ _ h |
    exact case37_2 _ _ _ _ _ _ h | exact case38_2 _ _ _ _ _ _ h | exact case40_2 _ _ _ _ _ _ h

end Matmul4x4.Proofs.FiveFamilyCuts
end
