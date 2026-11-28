import Matmul4x4.Proofs.WalshFastEnvelope
namespace Matmul4x4.Proofs.WalshPencilCheck
open WalshEnvelope WalshFastEnvelope

def acceptable (h : Nat) :=
  let n := totalH h
  if n=3 then decide (room h 3 2<12) || decide (over h 3 2=0)
  else if n=4 then let c := room h 4 0
                   decide (c≤21) && (decide (c<16) || decide (over h 4 0=0))
  else if n=6 then decide (room h 6 0<30) || decide (over h 6 0≤40)
  else true

def check : Nat → Nat → Bool
  | 0, i => acceptable (2*i)
  | n+1, i => check n (2*i) && check n (2*i+1)

theorem check_sound (n k i : Nat) (h : check n k=true) (lo : k*2^n≤i) (hi : i<(k+1)*2^n) :
    acceptable (2*i)=true := by
  induction n generalizing k with
  | zero =>
    simp at lo hi
    have e : k=i := by omega
    exact e ▸ h
  | succ n ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    simp only [Nat.pow_succ,Nat.add_mul,Nat.one_mul] at lo hi
    by_cases cut : i< (2*k+1)*2^n
    · apply ih (2*k) a _ cut
      omega
    · apply ih (2*k+1) b (by omega)
      simp only [Nat.add_mul,Nat.one_mul] at cut ⊢
      omega

end Matmul4x4.Proofs.WalshPencilCheck
