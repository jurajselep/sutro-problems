import Matmul4x4.Proofs.FiveFamilyCuts
import Matmul4x4.Proofs.Cap448FamilyTypes

namespace Matmul4x4.Proofs.Cap448Profiles

private def capacity (p c d b z h u : Nat) :=
  let spent := 480+2*h+u+2*b+c+8*z
  (2+b)*u - (if spent=4*d+8*p then c*(u-1) else 0)

private def necessary (p c d b z h u : Nat) : Bool :=
  let n := 2*p-d-b
  let f := capacity p c d b z h u
  decide (d+b≤2*p ∧ 2*c≤b ∧ 480+2*h+u+2*b+c+8*z≤4*d+8*p ∧
    (d-n-z)*(2-h)≤f ∧ (h=2 → 224≤7*n+4*f) ∧
    (h=3 → 32≤n+f) ∧ (h=4 → u=0 → b=0 → 32≤n ∨ 320≤4*(d-n)+9*n))

private theorem project (p c d n b z h u f : Nat) (data : FiveFamilyCuts.Counts p c d n b z h u f) :
    necessary p c d b z h u = true := by
  obtain ⟨inc,freq,vis,upper,tight,low,two,three,four⟩ := data
  have bound : f ≤ capacity p c d b z h u := by
    dsimp only [capacity]
    split
    · rename_i eq
      by_cases pos : 0<u
      · have extra := tight eq pos
        omega
      · have zero : u=0 := by omega
        simp [zero] at upper ⊢
        exact upper
    · simpa using upper
  have hn : 2*p-d-b=n := by omega
  unfold necessary
  rw [hn]
  apply decide_eq_true
  exact ⟨by omega, freq, vis, Nat.le_trans low bound, fun hh => by have := two hh; omega,
    fun hh => by have := three hh; omega, four⟩

abbrev Profile := Nat × Nat × Nat × Nat × Nat × Nat × Nat

/-- Multiplications, frequent operands, distinct endpoints, branch excess,
zero-tag leaves, major characters and near characters, respectively. -/
def possibilities : List Profile := [
  (36,0,51,0,0,3,6),
  (36,0,51,0,0,4,1),
  (36,0,51,0,0,4,2),
  (36,0,51,0,0,4,3),
  (36,0,51,0,0,4,4),
  (36,0,51,0,0,5,0),
  (36,0,51,0,0,5,1),
  (36,0,51,0,0,5,2),
  (36,0,51,0,0,6,0),
  (36,0,51,1,0,3,4),
  (36,0,51,1,0,4,0),
  (36,0,51,1,0,4,1),
  (36,0,51,1,0,4,2),
  (36,0,51,1,0,5,0),
  (36,0,51,2,0,4,0),
  (36,1,52,2,0,3,4),
  (36,1,52,2,0,3,5),
  (36,1,52,2,0,4,0),
  (36,1,52,2,0,4,1),
  (36,1,52,2,0,4,2),
  (36,1,52,2,0,4,3),
  (36,1,52,2,0,5,0),
  (36,1,52,2,0,5,1),
  (36,1,52,3,0,4,0),
  (36,1,52,3,0,4,1),
  (37,0,48,0,0,4,0),
  (38,0,46,0,0,2,2),
  (38,0,46,0,0,2,3),
  (38,0,46,0,0,2,4),
  (38,0,46,0,0,3,1),
  (38,0,46,0,0,3,2),
  (38,0,46,0,0,4,0),
  (38,0,46,1,0,2,2),
  (38,1,47,2,0,2,3),
  (39,0,43,0,0,2,0),
  (40,2,44,4,0,0,4),
  (40,2,44,4,0,0,5),
  (40,2,44,4,0,0,6),
  (40,2,44,4,0,1,2),
  (40,2,44,4,0,1,3),
  (40,2,44,4,0,1,4),
  (40,2,44,4,0,2,0),
  (40,2,44,4,0,2,1),
  (40,2,44,4,0,2,2),
  (40,2,44,4,0,3,0)]

open Pigeonhole
private def test (p c d : Nat) := (finList 11).all fun b => (finList 3).all fun z =>
  (finList 9).all fun h => (finList 17).all fun u =>
    decide (necessary p c d b z h u=true → (p,c,d,b.val,z.val,h.val,u.val)∈possibilities)
private theorem recover (p c d : Nat) (pass : test p c d=true)
    (b : Fin 11) (z : Fin 3) (h : Fin 9) (u : Fin 17) :
    necessary p c d b z h u=true → (p,c,d,b.val,z.val,h.val,u.val)∈possibilities :=
  of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ pass b) z) h) u)
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
private theorem sweep0 : test 35 0 52=true := by decide +kernel
private theorem sweep1 : test 36 0 50=true := by decide +kernel
private theorem sweep2 : test 36 0 51=true := by decide +kernel
private theorem sweep3 : test 36 1 51=true := by decide +kernel
private theorem sweep4 : test 36 1 52=true := by decide +kernel
private theorem sweep5 : test 36 2 52=true := by decide +kernel
private theorem sweep6 : test 37 0 48=true := by decide +kernel
private theorem sweep7 : test 37 1 49=true := by decide +kernel
private theorem sweep8 : test 37 2 50=true := by decide +kernel
private theorem sweep9 : test 37 3 51=true := by decide +kernel
private theorem sweep10 : test 38 0 46=true := by decide +kernel
private theorem sweep11 : test 38 1 47=true := by decide +kernel
private theorem sweep12 : test 38 2 48=true := by decide +kernel
private theorem sweep13 : test 38 3 49=true := by decide +kernel
private theorem sweep14 : test 39 0 43=true := by decide +kernel
private theorem sweep15 : test 39 1 44=true := by decide +kernel
private theorem sweep16 : test 40 2 43=true := by decide +kernel
private theorem sweep17 : test 40 2 44=true := by decide +kernel
theorem classify (p c d n b z h u f : Nat) (family : Cap448FamilyCounts.Family p c d)
    (data : FiveFamilyCuts.Counts p c d n b z h u f) : (p,c,d,b,z,h,u)∈possibilities := by
  have nec := project _ _ _ _ _ _ _ _ _ data
  have vis := data.visibility
  have freq := data.frequent
  rcases family with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact recover _ _ _ sweep0 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep1 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep2 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep3 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep4 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep5 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep6 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep7 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep8 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep9 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep10 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep11 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep12 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep13 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep14 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep15 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep16 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep17 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
end Matmul4x4.Proofs.Cap448Profiles
