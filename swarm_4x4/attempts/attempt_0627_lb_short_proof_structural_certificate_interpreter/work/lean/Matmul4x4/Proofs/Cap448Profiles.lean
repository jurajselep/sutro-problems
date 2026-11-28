import Matmul4x4.Proofs.Cap448ProfileTable
import Matmul4x4.Proofs.FiveFamilyCuts
import Matmul4x4.Proofs.Cap448FamilyTypes

namespace Matmul4x4.Proofs.Cap448Profiles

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

open Pigeonhole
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
