import Matmul4x4.Proofs.FiveOccupancyParity

namespace Matmul4x4.Proofs.Floor449Tiers
open Matmul4x4.Spec Pigeonhole Algebra SpaceTime FourUse TierDecomp Cap448FamilyProgram

/-- The endpoint obstructions use the four lowest address tiers before accounting
for the final reads at 0 and 1 and any reads in deeper tiers. -/
theorem shallow_floor (p : Program) (hv : ValidMatmul4x4 p) : 388≤shallow p := by
  by_cases h : shallow p≤387
  · obtain ⟨n,vs,a⟩ := PhysicalEndpointCensus.of_shallow p hv h
    obtain ⟨rfl,d,hi,near⟩ := FourMaskOutcome.only_five n vs a
    exact (FiveOccupancyParity.no_five vs a d hi near).elim
  · omega

private theorem seventh (a : Nat) (pos : 0<a) :
    tierContribution a + b2n (decide (36<a)) ≤ addrCost a := by
  by_cases deep : 36<a
  · have cost := addrCost_gt_of_gt_sq (k:=6) (a:=a) (by decide) deep
    have bound (s : Nat) := b2n_le_one (decide (a>s))
    have h0 := bound 0; have h1 := bound 1; have h4 := bound 4
    have h9 := bound 9; have h16 := bound 16; have h25 := bound 25; have h36 := b2n_le_one (decide (36<a))
    unfold tierContribution; omega
  · simpa [deep,b2n] using tierContribution_le_addrCost pos

private theorem source_cost (xs : List Nat) (pos : ∀ x∈xs, 0<x) :
    countGt 0 xs+countGt 1 xs+countGt 4 xs+countGt 9 xs+countGt 16 xs+countGt 25 xs+
      countGt 36 xs ≤ sumList addrCost xs := by
  rw [countGt_tiers_eq_sum_tierContribution]
  unfold countGt
  rw [←sumList_add]
  exact sumList_le _ _ _ (fun x hx => seventh x (pos x hx))

theorem decomposition (p : Program) (hv : ValidMatmul4x4 p) :
    shallow p+exitReadsAbove 0 p+exitReadsAbove 1 p+
      opsReadsAbove 16 p+exitReadsAbove 16 p+opsReadsAbove 25 p+exitReadsAbove 25 p+
      opsReadsAbove 36 p+exitReadsAbove 36 p ≤ p.cost := by
  obtain ⟨_,_,_,_,_,run,col⟩ := unpack_valid p hv
  obtain ⟨_,out,_⟩ := noDup_outputs_of_valid col
  have one (i : Inst) (hi : i∈p.ops) := source_cost (instSrcs i) (runOps_srcs_pos p.ops run i hi)
  have ops := sumList_le (fun i => countGt 0 (instSrcs i)+countGt 1 (instSrcs i)+
    countGt 4 (instSrcs i)+countGt 9 (instSrcs i)+countGt 16 (instSrcs i)+
    countGt 25 (instSrcs i)+countGt 36 (instSrcs i)) instReadCost p.ops
    (fun i hi => by rw [instReadCost_eq_sumList]; exact one i hi)
  have exits := source_cost p.outputs out
  simp only [sumList_add] at ops
  unfold shallow opsReadsAbove exitReadsAbove Program.cost
  rw [foldl_add_eq_sumList,foldl_add_eq_sumList]
  omega

/-- At the next floor every reserved tier is tight, including the previously
unreserved seventh tier of source and exit addresses above 36. -/
theorem at_floor (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost≤449) :
    shallow p=388 ∧ exitReadsAbove 0 p=16 ∧ exitReadsAbove 1 p=15 ∧
    opsReadsAbove 16 p+exitReadsAbove 16 p=20 ∧
    opsReadsAbove 25 p+exitReadsAbove 25 p=10 ∧
    opsReadsAbove 36 p=0 ∧ exitReadsAbove 36 p=0 := by
  obtain ⟨hlen,_,hnd,_,_,run,col⟩ := unpack_valid p hv
  obtain ⟨nout,out,nd⟩ := noDup_outputs_of_valid col
  have t16 := CutwidthM1.cutwidth_tier16_ge_20 p hlen hnd run col
  have t25 := RankLossResult.rank_loss_reads p hv 25
  have e0 := countGt_ge_sub 0 p.outputs out nd
  have e1 := countGt_ge_sub 1 p.outputs out nd
  have low := shallow_floor p hv
  have total := decomposition p hv
  unfold exitReadsAbove at *
  omega

private theorem member_le_sum {α : Type} (xs : List α) (fn : α → Nat) (x : α) (mem : x∈xs) :
    fn x≤sumList fn xs := by
  induction xs with
  | nil => contradiction
  | cons y xs ih =>
    rw [sumList_cons]
    rcases List.mem_cons.mp mem with e|h
    · subst y; omega
    · have := ih h; omega

private theorem no_large (xs : List Nat) (zero : countGt 36 xs=0) (a : Nat) (mem : a∈xs) : a≤36 := by
  have bound := member_le_sum xs (fun x => b2n (decide (x>36))) a mem
  change sumList (fun x => b2n (decide (x>36))) xs=0 at zero
  rw [zero] at bound
  by_cases big : 36<a
  · simp [big,b2n] at bound

  · omega

theorem address_bound (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost≤449) :
    (∀ i∈p.ops, ∀ a∈instSrcs i, a≤36) ∧ (∀ a∈p.outputs, a≤36) := by
  obtain ⟨_,_,_,_,_,ops,exits⟩ := at_floor p hv cap
  refine ⟨?_,no_large _ exits⟩
  intro i hi
  have h := member_le_sum p.ops (fun j => countGt 36 (instSrcs j)) i hi
  unfold opsReadsAbove at ops
  exact no_large _ (by omega)

open CutwidthM1

def reads (p : Program) := allSrcs p.ops ++ p.outputs

private theorem count_exact_nodup (s : Nat) (xs : List Nat)
    (exactCount : countGt s (dedupNat xs) = countGt s xs) :
    (xs.filter (fun x => decide (s<x))).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have le := countGt_dedupNat_le s xs
    by_cases old : x∈xs
    · simp only [dedupNat,decide_eq_true old,ite_true] at exactCount
      have raw : countGt s (x::xs) = b2n (decide (x>s)) + countGt s xs := rfl
      rw [raw] at exactCount
      have small : ¬s<x := by
        intro big
        have one : b2n (decide (x>s)) = 1 := by simp [big,b2n]
        omega
      simp [small,ih (by simpa [small,b2n] using exactCount)]
    · simp only [dedupNat,decide_eq_false old,Bool.false_eq_true,ite_false] at exactCount
      change b2n (decide (x>s)) + countGt s (dedupNat xs) =
        b2n (decide (x>s)) + countGt s xs at exactCount
      have good := ih (by omega)
      by_cases big : s<x <;> simp [big,good,old]

/-- The complete operand-and-output read stream of a floor program uses exactly 35
physical addresses. It touches all 25 lower addresses, and every read above 25 has
a distinct address, including exit reads. -/
theorem global_addresses (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost≤449) :
    (dedupNat (reads p)).length=35 ∧
    (∀ x, 1≤x → x≤25 → x∈reads p) ∧
    ((reads p).filter (fun x => decide (25<x))).Nodup := by
  obtain ⟨_,_,_,_,budget,_,_⟩ := at_floor p hv cap
  obtain ⟨_,_,_,_,_,run,col⟩ := unpack_valid p hv
  have out := (collectOutputs_props p.outputs col).2.1
  have cnt : countGt 25 (reads p)=10 := by
    rw [reads,countGt_append,←sumList_ops_eq_countGt_allSrcs]
    exact budget
  let dd := dedupNat (reads p)
  have pos (x) (mem : x∈dd) : 1≤x := by
    obtain ha|ha := List.mem_append.mp ((mem_dedupNat _).mp mem)
    · exact allSrcs_pos_of_runOps p.ops run x ha
    · exact out x ha
  obtain ⟨pre,i,tail,m,c,next,c',f,cf,hp,_,_,_,_,_,width⟩ := RankLossResult.rank_loss_live p hv
  have use (x) (hit : x∈liveTau (i::tail) p.outputs) : x∈dd := by
    apply (mem_dedupNat _).mpr
    obtain ha|ha := List.mem_append.mp (liveAt_sub_allSrcs_append_outs _ _
      ((mem_dedupNat _).mp hit))
    · apply List.mem_append_left
      rw [hp,allSrcs_append]
      exact List.mem_append_right _ ha
    · exact List.mem_append_right _ ha
  have lower := noDup_sublist_le 0 (noDup_dedupNat (liveAt (i::tail) p.outputs)) use
  change (liveTau (i::tail) p.outputs).length ≤ dd.length at lower
  have nd : NoDup dd := noDup_dedupNat _
  have bound := countGt_ge_sub 25 dd pos nd
  have high : countGt 25 dd ≤ 10 := Nat.le_trans (countGt_dedupNat_le 25 (reads p)) (Nat.le_of_eq cnt)
  have count : countGt 25 dd=10 := by omega
  have size : dd.length=35 := by omega
  refine ⟨size,?_,count_exact_nodup _ _ (count.trans cnt.symm)⟩
  intro x xlo xhi
  apply Classical.byContradiction
  intro missing
  have out : x∉dd := fun h => missing ((mem_dedupNat _).mp h)
  have enlarged : NoDup (x::dd) := ⟨out,nd⟩
  have forced := countGt_ge_sub 25 (x::dd) (fun y mem => by
    rcases List.mem_cons.mp mem with e|e
    · exact e ▸ xlo
    · exact pos y e) enlarged
  have small : ¬x>25 := by omega
  change b2n (decide (x>25)) + countGt 25 dd ≥ (x::dd).length - 25 at forced
  simp only [decide_eq_false small,b2n_false,Nat.zero_add,List.length_cons,size,count] at forced
  omega

#print axioms global_addresses
#print axioms shallow_floor
#print axioms at_floor
#print axioms address_bound
end Matmul4x4.Proofs.Floor449Tiers
