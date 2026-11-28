import Matmul4x4.Proofs.SchurWord

namespace Matmul4x4.Proofs.SchurMinimizers
open Pigeonhole SchurThree SchurRankOne SchurSelection SchurWord
set_option maxRecDepth 16384
set_option maxHeartbeats 120000000

/-- Size of the left kernel of a three-by-three matrix. Four kernel vectors
are equivalent to rank one over GF(2). -/
def kernelSize (r : M) := vectors.countP (fun x => act r x == 0)

def rankValue (k : Nat) : Nat :=
  match k with
  | 1 => 80
  | 2 => 88
  | 4 => 72
  | 8 => 168
  | _ => 0

private theorem rankCheck : (List.finRange 512).all (fun r : M => zeros r == rankValue (kernelSize r)) = true := by decide +kernel

theorem bottom_by_kernel (r : M) : zeros r = rankValue (kernelSize r) := by
  have h := List.all_eq_true.mp rankCheck r (by simp)
  exact eq_of_beq h

theorem seventy_two_iff (r : M) : zeros r=72 ↔ kernelSize r=4 := by
  rw [bottom_by_kernel]
  generalize kernelSize r=k
  unfold rankValue
  split <;> simp_all

theorem rank_one_count : ((List.finRange 512).filter (fun r : M => kernelSize r == 4)).length=49 := by decide +kernel

/-- All and only the minimizers have their support inside the lower block
and that lower block has rank one. Its 49 possibilities yield 49 distinct W. -/
theorem minimum_iff (w : Block) : actualCount w=4608 ↔
    w.a=false ∧ w.u=0 ∧ w.v=0 ∧ kernelSize w.d=4 := by
  rw [count_exact]
  constructor
  · intro score
    have top : w.a=false := by
      cases bit : w.a with
      | false => rfl
      | true => have h := top_one w bit; omega
    have rc : w.u=0 ∧ w.v=0 := by
      by_cases h : w.u≠0 ∨ w.v≠0
      · have count := off_diagonal w top h; omega
      · constructor
        · by_cases hu : w.u=0; exact hu; exact False.elim (h (Or.inl hu))
        · by_cases hv : w.v=0; exact hv; exact False.elim (h (Or.inr hv))
    have eq := bottom_only w top rc.1 rc.2
    exact ⟨top,rc.1,rc.2,(seventy_two_iff w.d).mp (by omega)⟩
  · rintro ⟨top,u,v,k⟩
    rw [bottom_only w top u v,(seventy_two_iff w.d).mpr k]

def minimizingWords : List Word := ((List.finRange 512).filter (fun r : M => kernelSize r == 4)).map
  (fun r => toWord ⟨false,0,0,r⟩)

theorem minimizer_count : minimizingWords.length=49 := by simp [minimizingWords,rank_one_count]
theorem minimizer_distinct : minimizingWords.Nodup := by decide +kernel

theorem word_minimum_iff (w : Word) : actualCount (ofWord w)=4608 ↔ w∈minimizingWords := by
  rw [minimum_iff]
  constructor
  · rintro ⟨ha,hu,hv,hk⟩
    have equal : ofWord w=⟨false,0,0,(ofWord w).d⟩ := by
      generalize ofWord w=b at *
      cases b; simp_all
    apply List.mem_map.mpr
    refine ⟨(ofWord w).d,?_,?_⟩
    · simp [hk]
    · rw [←equal,to_of]
  · intro mem
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    have k : kernelSize r=4 := by simpa using hr
    rw [←eq,of_to]
    exact ⟨rfl,rfl,rfl,k⟩

private theorem bottom_gap (r : M) (hk : kernelSize r≠4) : 80≤zeros r := by
  have lo := bottom_floor r
  rw [bottom_by_kernel] at *
  generalize kernelSize r=k at *
  unfold rankValue at *
  split at * <;> omega

/-- Excluding the 49 minimizing words raises the floor by 96 failures. -/
theorem next_floor (w : Word) (h : w∉minimizingWords) : 4704≤actualCount (ofWord w) := by
  let b := ofWord w
  have no : ¬(b.a=false ∧ b.u=0 ∧ b.v=0 ∧ kernelSize b.d=4) := fun e => h ((word_minimum_iff w).mp ((minimum_iff b).mpr e))
  change 4704≤actualCount b
  rw [count_exact]
  cases top : b.a with
  | true => exact top_one b top
  | false =>
    by_cases off : b.u≠0 ∨ b.v≠0
    · rw [off_diagonal b top off]; decide
    · have u : b.u=0 := by by_cases hh : b.u=0; exact hh; exact False.elim (off (Or.inl hh))
      have v : b.v=0 := by by_cases hh : b.v=0; exact hh; exact False.elim (off (Or.inr hh))
      have gap := bottom_gap b.d (fun k => no ⟨top,u,v,k⟩)
      rw [bottom_only b top u v]; omega

/-- The second distinct failure count is also attained, at the E11 functional. -/
theorem next_attains : actualCount (ofWord 1)=4704 := by
  let w : Block := ⟨true,0,0,0⟩
  change actualCount w=4704
  rw [count_exact]
  have iz : ∀ d : M, inner 0 d=false := by decide +kernel
  have per (d : M) (hd : d∈gl) : blockCount w d=28 := by
    have val (u v : V) : (!form w (matrix d u v)).toNat = (!bxor true (dot (act (inv d) u) v)).toNat := by
      simp only [w,form,matrix,iz,dot_zero,Bool.true_and,bxor_false]
      cases dot (act (inv d) u) v <;> rfl
    have unit (u : V) : fiber w d u=(if u=0 then 0 else 4) := by
      unfold fiber; simp only [val]
      by_cases eq : u=0
      · subst u; simp [act_zero,dot_zero, bxor,sumList_const]
      · have nonzero : act (inv d) u≠0 := by
          intro hit
          have back := congrArg (act d) hit
          rw [(inverse_action d hd u).2,act_zero] at back
          exact eq back
        rw [balanced _ true nonzero,ite_eq_right eq]
    rw [blockCount,funext unit,seven]
  have sums := sumList_le (blockCount w) (fun _ => 28) gl (fun d hd => Nat.le_of_eq (per d hd))
  have floor := top_one w (by rfl)
  rw [sumList_const,gl_length] at sums
  change sumList (blockCount w) gl = 4704
  change 4704 ≤ sumList (blockCount w) gl at floor
  omega

end Matmul4x4.Proofs.SchurMinimizers
