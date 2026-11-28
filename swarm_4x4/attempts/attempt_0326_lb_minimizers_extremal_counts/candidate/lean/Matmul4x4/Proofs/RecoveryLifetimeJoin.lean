import Matmul4x4.Proofs.QuadraticLifetime
import Matmul4x4.Proofs.BackwardLinearReads

namespace Matmul4x4.Proofs.RecoveryLifetimeJoin

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.CutwidthM1
open Matmul4x4.Proofs.BackwardLinearReads Matmul4x4.Proofs.QuadraticLifetime

private theorem linear_ports_le (S : Nat) (ops : List Inst) :
    countGt S (linearReadPorts ops) ≤ countGt S (allSrcs ops) := by
  induction ops with
  | nil => exact Nat.le_refl _
  | cons i rest ih =>
    change countGt S (linearSrcs i ++ linearReadPorts rest) ≤
      countGt S (instSrcs i ++ allSrcs rest)
    rw [countGt_append, countGt_append]
    cases i <;> simp only [linearSrcs, instSrcs, show countGt S [] = 0 from rfl] <;> omega

/-- The recovery interval ends at the lifetime cut. Charge its recovered rank,
    an earlier prefix, the live cut versions, and new suffix versions on
    disjoint read occurrences of one instruction list. -/
theorem recovery_cut_budget (S : Nat) (early recovery post : List Inst)
    (outs targets : List Nat)
    {m cut final : Mem} {c cc cf : Nat}
    (hr : runOps m c recovery = some (cut,cc))
    (_hpost : runOps cut cc post = some (final,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hcheap : ∀ a ∈ targets, a ≤ S)
    (cheap vs : List LinVec) (ev : Nat → LinVec → Bool)
    (hz : ∀ j, ev j vZero = false)
    (hadd : ∀ j x y, ev j (vAdd x y) = bxor (ev j x) (ev j y))
    (hkill : ∀ j x, x ∈ cheap → ev j x = false)
    (hpiv : ∀ i j, i < vs.length → j < vs.length →
      ev j (nthDef vZero vs i) = (i == j))
    (hcut : ∀ a ∈ linearDemand targets recovery, a ≤ S →
      ∀ v, memGet m a = some v → InSpan linXorMod cheap (lOfPoly v))
    (hvs : ∀ x ∈ vs, ∃ a ∈ targets, ∃ v, memGet cut a = some v ∧ lOfPoly v = x) :
    countGt S (allSrcs early) + vs.length + countGt S (liveTau post outs) +
        newReadCount S post outs ≤ countGt S (allSrcs ((early ++ recovery) ++ post) ++ outs) := by
  have rank := recovery_rank_charge S recovery targets hr hd hcheap cheap vs ev
    hz hadd hkill hpiv hcut hvs
  have ports := demandedLinearPorts_le S targets recovery
  have instr := linear_ports_le S recovery
  have ledger := prefix_cut_new_reads S (early ++ recovery) post outs
  rw [allSrcs_append, countGt_append] at ledger
  omega

private theorem demanded_high_has_port (S : Nat) (ops : List Inst) (targets : List Nat)
    (hcheap : ∀ a ∈ targets, a ≤ S) {a : Nat} (hd : a ∈ linearDemand targets ops)
    (hh : S < a) : a ∈ allSrcs ops := by
  rcases linearDemand_cut_read ops targets hd with ⟨pre,i,tail,rfl,_,_,hs⟩ | ⟨ht,_⟩
  · have hs' : a ∈ instSrcs i := by
      cases i <;> simp_all [linearSrcs]
    rw [allSrcs_append]
    apply List.mem_append_right
    exact List.mem_append_left _ hs'
  · exact False.elim (Nat.not_lt_of_ge (hcheap a ht) hh)

/-- If the discarded origin has no linear contribution outside the cheap span,
    its retention read and the linear recovery rank charge separate prefix
    ports even when both demands occur in the same interval. -/
theorem retained_origin_and_recovery_budget (S : Nat) (u v : Fin 32)
    (early recovery post : List Inst) (outs targets : List Nat) (old out : Nat)
    {birth cut : Mem} {c cc : Nat}
    (hr : runOps birth c recovery = some (cut,cc))
    (hd : ∀ a w, memGet birth a = some w → ValidDeg w)
    (hcheap : ∀ a ∈ targets, a ≤ S)
    (cheap vs : List LinVec) (ev : Nat → LinVec → Bool)
    (hz : ∀ j, ev j vZero = false)
    (hadd : ∀ j x y, ev j (vAdd x y) = bxor (ev j x) (ev j y))
    (hkill : ∀ j x, x ∈ cheap → ev j x = false)
    (hpiv : ∀ i j, i < vs.length → j < vs.length →
      ev j (nthDef vZero vs i) = (i == j))
    (hcut : ∀ a ∈ linearDemand targets recovery, a ≤ S →
      ∀ w, memGet birth a = some w → InSpan linXorMod cheap (lOfPoly w))
    (hvs : ∀ x ∈ vs, ∃ a ∈ targets, ∃ w, memGet cut a = some w ∧ lOfPoly w = x)
    (hunique : ∀ a, component u v birth a = true → a = old)
    (hdiscard : old ∈ recovery.map instDst)
    (hquiet : ∀ a, recomputed u v birth recovery a = false)
    (hcarry : ∃ a, component u v cut a = true ∧ cutRead post out a)
    (hlinear : ∀ w, memGet birth old = some w → InSpan linXorMod cheap (lOfPoly w))
    (hold : S < old) :
    countGt S (allSrcs early) + vs.length + 1 + countGt S (liveTau post outs) +
        newReadCount S post outs ≤ countGt S (allSrcs ((early ++ recovery) ++ post) ++ outs) := by
  let sources := (expensiveCut S targets recovery).filter (· != old)
  have rank : vs.length ≤ sources.length := by
    apply recovery_rank_le_of_cover recovery targets sources hr hd cheap vs ev
      hz hadd hkill hpiv _ hvs
    intro a ha hs w hw
    by_cases eq : a = old
    · subst a
      exact hlinear w hw
    · by_cases h : a ≤ S
      · exact hcut a ha h w hw
      · exact False.elim (hs (List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨(mem_dedupNat _).mpr ha, decide_eq_true (by omega)⟩, by simp [eq]⟩))
  have oldRead := discarded_retention_prefix_read u v recovery post hr old out
    hunique hdiscard hquiet hcarry
  have charged : (old :: sources).length ≤
      ((allSrcs recovery).filter (fun a => S < a)).length := by
    apply noDup_sublist_le 0
    · change old ∉ sources ∧ NoDup sources
      exact ⟨by simp [sources], noDup_filter _ (noDup_filter _ (noDup_dedupNat _))⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | hs
      · exact List.mem_filter.mpr ⟨oldRead, decide_eq_true hold⟩
      · obtain ⟨hm,hh⟩ := List.mem_filter.mp (List.mem_filter.mp hs).1
        exact List.mem_filter.mpr
          ⟨demanded_high_has_port S recovery targets hcheap ((mem_dedupNat _).mp hm)
            (of_decide_eq_true hh), hh⟩
  rw [Matmul4x4.Proofs.FourUse.filter_gt_len_eq_countGt] at charged
  have ledger := prefix_cut_new_reads S (early ++ recovery) post outs
  rw [allSrcs_append, countGt_append] at ledger
  simp only [List.length_cons] at charged
  omega

end Matmul4x4.Proofs.RecoveryLifetimeJoin
