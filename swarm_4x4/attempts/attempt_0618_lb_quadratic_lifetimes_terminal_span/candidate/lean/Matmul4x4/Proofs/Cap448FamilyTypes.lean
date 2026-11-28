import Matmul4x4.Proofs.TwoFinalCuts
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.Cap448FamilyCounts
def Family (p c vertices : Nat) : Prop := (p=35 ∧ c=0 ∧ vertices=52) ∨ (p=36 ∧ c=0 ∧ vertices=50) ∨ (p=36 ∧ c=0 ∧ vertices=51) ∨ (p=36 ∧ c=1 ∧ vertices=51) ∨ (p=36 ∧ c=1 ∧ vertices=52) ∨ (p=36 ∧ c=2 ∧ vertices=52) ∨ (p=37 ∧ c=0 ∧ vertices=48) ∨ (p=37 ∧ c=1 ∧ vertices=49) ∨ (p=37 ∧ c=2 ∧ vertices=50) ∨ (p=37 ∧ c=3 ∧ vertices=51) ∨ (p=38 ∧ c=0 ∧ vertices=46) ∨ (p=38 ∧ c=1 ∧ vertices=47) ∨ (p=38 ∧ c=2 ∧ vertices=48) ∨ (p=38 ∧ c=3 ∧ vertices=49) ∨ (p=39 ∧ c=0 ∧ vertices=43) ∨ (p=39 ∧ c=1 ∧ vertices=44) ∨ (p=40 ∧ c=2 ∧ vertices=43) ∨ (p=40 ∧ c=2 ∧ vertices=44)
def FamilyInt (p c vertices : Int) : Prop := (p=35 ∧ c=0 ∧ vertices=52) ∨ (p=36 ∧ c=0 ∧ vertices=50) ∨ (p=36 ∧ c=0 ∧ vertices=51) ∨ (p=36 ∧ c=1 ∧ vertices=51) ∨ (p=36 ∧ c=1 ∧ vertices=52) ∨ (p=36 ∧ c=2 ∧ vertices=52) ∨ (p=37 ∧ c=0 ∧ vertices=48) ∨ (p=37 ∧ c=1 ∧ vertices=49) ∨ (p=37 ∧ c=2 ∧ vertices=50) ∨ (p=37 ∧ c=3 ∧ vertices=51) ∨ (p=38 ∧ c=0 ∧ vertices=46) ∨ (p=38 ∧ c=1 ∧ vertices=47) ∨ (p=38 ∧ c=2 ∧ vertices=48) ∨ (p=38 ∧ c=3 ∧ vertices=49) ∨ (p=39 ∧ c=0 ∧ vertices=43) ∨ (p=39 ∧ c=1 ∧ vertices=44) ∨ (p=40 ∧ c=2 ∧ vertices=43) ∨ (p=40 ∧ c=2 ∧ vertices=44)
end Matmul4x4.Proofs.Cap448FamilyCounts
