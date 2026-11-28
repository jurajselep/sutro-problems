import Matmul4x4.Proofs.RankLossResult
import Matmul4x4.Proofs.OneShotPair

namespace Matmul4x4.Proofs.SaturatedCut

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.CutwidthM1 Matmul4x4.Proofs.SpaceTime

private def above (S : Nat) (xs : List Nat) := xs.filter (fun a => decide (S < a))

private theorem length_above (S : Nat) (xs : List Nat) :
    (above S xs).length = countGt S xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold above countGt at ih ⊢
    by_cases h : S < a <;>
      simp [sumList, h, ← ih, Nat.add_comm]

private theorem nodup_above_of_tight (S : Nat) (xs : List Nat)
    (h : countGt S xs ≤ countGt S (dedupNat xs)) : (above S xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    have hle := countGt_dedupNat_le S xs
    have hs : countGt S (a :: xs) = countGt S [a] + countGt S xs := countGt_append S [a] xs
    by_cases hm : a ∈ xs
    · have hd : dedupNat (a :: xs) = dedupNat xs := by simp [dedupNat, hm]
      rw [hs, hd] at h
      have hn : ¬ S < a := by
        intro ha
        have h1 : countGt S [a] = 1 := by rw [← length_above]; simp [above, ha]
        omega
      simpa [above, hn] using ih (by omega)
    · have hd : dedupNat (a :: xs) = a :: dedupNat xs := by simp [dedupNat, hm]
      rw [hs, hd, show countGt S (a :: dedupNat xs) =
        countGt S [a] + countGt S (dedupNat xs) from countGt_append S [a] _] at h
      have ht := ih (by omega)
      by_cases ha : S < a
      · simp only [above, List.filter_cons, decide_eq_true ha, ite_true, List.nodup_cons]
        exact ⟨fun hh => hm (List.mem_filter.mp hh).1, ht⟩
      · simpa [above, ha] using ht

/-- At a saturated rank-loss cut, high addresses pay for distinct live cells.
    The full source-and-exit stream therefore reads each high address at most once. -/
theorem high_sources_nodup (p : Program) (hv : ValidMatmul4x4 p)
    (hbudget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    List.Nodup ((allSrcs p.ops ++ p.outputs).filter (fun a => decide (25 < a))) := by
  obtain ⟨pre, post, hsplit, hwidth, _⟩ := RankLossResult.rank_loss_cut p hv
  obtain ⟨_, _, _, f, cost, hr, hc⟩ := unpack_valid p hv
  let reads := allSrcs p.ops ++ p.outputs
  have hpositive : ∀ a ∈ reads, a ≥ 1 := by
    intro a ha
    rcases List.mem_append.mp ha with hi | ho
    · exact allSrcs_pos_of_runOps p.ops hr a hi
    · exact (collectOutputs_props p.outputs hc).2.1 a ho
  have hsub : ∀ a ∈ liveTau post p.outputs, a ∈ dedupNat reads := by
    intro a ha
    have hm := liveAt_sub_allSrcs_append_outs post p.outputs ((mem_dedupNat _).mp ha)
    apply (mem_dedupNat _).mpr
    dsimp [reads]
    rw [hsplit, allSrcs_append, List.append_assoc]
    exact List.mem_append_right _ hm
  have hlen := noDup_sublist_le 0 (noDup_dedupNat (liveAt post p.outputs)) hsub
  change (liveTau post p.outputs).length ≤ (dedupNat reads).length at hlen
  have hcount := countGt_ge_sub 25 (dedupNat reads)
    (fun a ha => hpositive a ((mem_dedupNat _).mp ha)) (noDup_dedupNat _)
  have htotal : countGt 25 reads = opsReadsAbove 25 p + exitReadsAbove 25 p := by
    dsimp [reads, opsReadsAbove, exitReadsAbove]
    rw [countGt_append, sumList_ops_eq_countGt_allSrcs]
  exact nodup_above_of_tight 25 reads (by omega)

/-- If ten reads pay for the high live cells, two distinct original high inputs
    cannot share a single ADD or SUB in this same trace. -/
theorem no_shared_high_import (p : Program) (hv : ValidMatmul4x4 p)
    (hbudget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10)
    (u v : Fin 32) (hne : u ≠ v)
    (hu : 25 < nthDef 0 p.inputs u.val) (hv' : 25 < nthDef 0 p.inputs v.val)
    (pre post : List Inst) (i : Inst) (dst : Nat)
    (hsp : p.ops = pre ++ i :: post)
    (hi : i = .add dst (nthDef 0 p.inputs u.val) (nthDef 0 p.inputs v.val) ∨
          i = .sub dst (nthDef 0 p.inputs u.val) (nthDef 0 p.inputs v.val)) : False := by
  have hnd := high_sources_nodup p hv hbudget
  change (above 25 (allSrcs p.ops ++ p.outputs)).Nodup at hnd
  rw [hsp, allSrcs_append] at hnd
  simp only [allSrcs, List.append_assoc, above, List.filter_append] at hnd
  have hleft := (List.nodup_append.mp hnd).2.2
  have hright := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.2
  apply OneShotPair.cannot_share p hv u v hne pre post i dst hsp hi
  intro t ht
  have ht' : t = u ∨ t = v := by simpa using ht
  have hhigh : 25 < nthDef 0 p.inputs t.val := ht'.elim (fun h => h ▸ hu) (fun h => h ▸ hv')
  have hsrc : nthDef 0 p.inputs t.val ∈ instSrcs i := by
    rcases ht' with rfl | rfl <;> rcases hi with rfl | rfl <;> simp [instSrcs]
  have hmid := List.mem_filter.mpr ⟨hsrc, decide_eq_true hhigh⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    exact hleft _ (List.mem_filter.mpr ⟨ha, decide_eq_true hhigh⟩) _
      (List.mem_append_left _ hmid) rfl
  · intro ha
    exact hright _ hmid _ (List.mem_append_left _
      (List.mem_filter.mpr ⟨ha, decide_eq_true hhigh⟩)) rfl
  · intro ha
    exact hright _ hmid _ (List.mem_append_right _
      (List.mem_filter.mpr ⟨ha, decide_eq_true hhigh⟩)) rfl

end Matmul4x4.Proofs.SaturatedCut
