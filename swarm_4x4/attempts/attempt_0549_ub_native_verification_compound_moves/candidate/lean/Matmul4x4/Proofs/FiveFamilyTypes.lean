import Matmul4x4.Proofs.TwoFinalCuts
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.FiveFamilyCounts
def Family (p c vertices : Nat) : Prop := (p=36 ∧ c=0 ∧ vertices=50) ∨ (p=36 ∧ c=1 ∧ vertices=51) ∨ (p=37 ∧ c=2 ∧ vertices=50) ∨ (p=38 ∧ c=2 ∧ vertices=48) ∨ (p=40 ∧ c=2 ∧ vertices=43)
def FamilyInt (p c vertices : Int) : Prop := (p=36 ∧ c=0 ∧ vertices=50) ∨ (p=36 ∧ c=1 ∧ vertices=51) ∨ (p=37 ∧ c=2 ∧ vertices=50) ∨ (p=38 ∧ c=2 ∧ vertices=48) ∨ (p=40 ∧ c=2 ∧ vertices=43)
end Matmul4x4.Proofs.FiveFamilyCounts
