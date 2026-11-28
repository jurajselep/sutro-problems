import Matmul4x4.Proofs.NestedPivotResidency
import Matmul4x4.Proofs.SuffixReadSignatures
import Matmul4x4.Proofs.ReentryEscrow

namespace Matmul4x4.Proofs.PivotSignatureJoin

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.CutwidthM1 Matmul4x4.Proofs.SpaceTime
open Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.DependencyPaths
open Matmul4x4.Proofs.NestedPivotResidency Matmul4x4.Proofs.SuffixReadSignatures
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.LoomisWhitney
open Matmul4x4.Proofs.EvictionCharge

/-- The index of each paid suffix port refers to an occurrence in source order.
    Exit ports follow the last instruction. -/
def paidSites (post : List Inst) (out : List Nat) : List Nat :=
  List.range (((allSrcs post ++ out).filter (fun a => decide (25 < a))).length)

private theorem filter_length (S : Nat) (xs : List Nat) :
    (xs.filter (fun a => decide (S < a))).length = countGt S xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : S < a <;> simp [countGt, h, ih, Nat.add_comm]

open Matmul4x4.Proofs.ReentryEscrow Matmul4x4.Proofs.FourUse

/-- Slow debits use actual high multiplication ports. The current status is
carried into the suffix so that a pre-cut loss can charge a post-cut read. -/
theorem slow_charges_le_paid_mul (S : Nat) (x : LinVec) (nonzero : x ≠ vZero)
    (out : List Nat) (ops : List Inst) (m : Mem) (s : Status)
    (state : s.cheap = true ↔ resident S m x) :
    slowCharges s (observeTrace S x out m ops) ≤
      countGt S (allSrcs (ops.filter isMulInst)) := by
  induction ops generalizing m s with
  | nil => simp [observeTrace, slowCharges]
  | cons i tail ih =>
    cases step : stepInst m 0 i with
    | none => simp [observeTrace, step, slowCharges]
    | some pair =>
      obtain ⟨next, cost⟩ := pair
      let e := observe S m next i tail out x
      have hstate : (s.next e).cheap = true ↔ resident S next x := by
        rw [Status.cheap_next]
        classical
        change decide (resident S next x) = true ↔ resident S next x
        exact ⟨of_decide_eq_true, decide_eq_true⟩
      have htail := ih next (s.next e) hstate
      have hhere : s.slowCharge e ≤
          countGt S (allSrcs ([i].filter isMulInst)) := by
        cases s with
        | cold | resident | restored => simp [Status.slowCharge]
        | lost =>
          cases hd : e.demand with
          | false => simp [Status.slowCharge, hd, Bool.toNat]
          | true =>
            have hn : ¬resident S m x := by
              simpa [Status.cheap] using state
            have hpay : Status.lost.slowCharge e = 1 := by
              simp [Status.slowCharge, hd, Bool.toNat]
            obtain ⟨hprod, a, ha, high, _⟩ := slow_charge_source nonzero step hn hpay
            have hm : isMulInst i = true := hprod.1
            have hmem : a ∈ (instSrcs i).filter (fun b => decide (S < b)) :=
              List.mem_filter.mpr ⟨ha, by simpa using high⟩
            have hpos := List.length_pos_of_mem hmem
            have hle : 1 ≤ ((instSrcs i).filter (fun b => decide (S < b))).length := by omega
            simpa [hpay, hm, allSrcs, ← filter_length] using hle
      have hsplit : countGt S (allSrcs ((i :: tail).filter isMulInst)) =
          countGt S (allSrcs ([i].filter isMulInst)) +
          countGt S (allSrcs (tail.filter isMulInst)) := by
        cases h : isMulInst i <;>
          simp [h, allSrcs, countGt, sumList_append]
      rw [hsplit]
      simp only [observeTrace, step, slowCharges]
      exact Nat.add_le_add hhere htail

/-- The typed cut and the paid signature universe refer to the same suffix.
    With ten independent witnesses, a separator at any paid site consumes
    an eleventh read. The witness hypothesis is expressed in occurrence
    coordinates and can be supplied by a physical suffix replay. -/
theorem tight_typed_cut_signature_constraints (p : Program) (valid : ValidMatmul4x4 p)
    (budget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    ∃ pre head tail m c, p.ops = pre ++ head :: tail ∧
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c) ∧
      let final := permanent (head :: tail) p.outputs
      let need := operands (head :: tail) p.outputs
      let z := need.filter (quadResident m)
      (3 ≤ final.length + z.length) ∧
      (count low final + count low z + count low (instSrcs head) ≤ 4) ∧
      (count middle final + count middle z + count middle (instSrcs head) ≤ 5) ∧
      (∀ keep : Nat → Bool,
        count keep (quadReads (List.zip p.inputs (symbolicInputs 4)) pre) +
        count keep z + (if keep (instDst head) then 1 else 0) ≤
          count keep (quadReads (List.zip p.inputs (symbolicInputs 4)) p.ops)) ∧
      (∀ x : LinVec, x ≠ vZero → ∀ s : Status,
        (s.cheap = true ↔ resident 25 m x) →
        slowCharges s (observeTrace 25 x p.outputs m (head :: tail)) ≤
          countGt 25 (allSrcs ((head :: tail).filter isMulInst))) ∧
      (∀ (sig : Nat → Signature) (ws : List Signature), ws.length = 10 →
        (∀ w ∈ ws, InSpan portSpace ((paidSites (head :: tail) p.outputs).map sig) w) →
        (∀ i j, i < ws.length → j < ws.length →
          nthDef portSpace.zero ws i j = (i == j)) →
        (∀ j ∈ paidSites (head :: tail) p.outputs,
          ∀ k ∈ paidSites (head :: tail) p.outputs, j ≠ k → sig j ≠ sig k) ∧
        (∀ j ∈ paidSites (head :: tail) p.outputs, ∀ test : Signature → Bool,
          test portSpace.zero = false →
          (∀ x y, test (portSpace.add x y) = bxor (test x) (test y)) →
          (∀ w ∈ ws, test w = false) → test (sig j) = false)) := by
  obtain ⟨pre, head, tail, m, c, hsplit, hrun, _, hquad, _, _, hlo, hmid, _, hcharge⟩ :=
    tight_typed_nested_cut p valid budget
  refine ⟨pre, head, tail, m, c, hsplit, hrun, hquad, hlo, hmid, hcharge, ?_, ?_⟩
  · intro x nonzero s hs
    exact slow_charges_le_paid_mul 25 x nonzero p.outputs (head :: tail) m s hs
  have hop : opsReadsAbove 25 p =
      countGt 25 (allSrcs pre) + countGt 25 (allSrcs (head :: tail)) := by
    unfold opsReadsAbove
    rw [hsplit, sumList_append, sumList_ops_eq_countGt_allSrcs,
      sumList_ops_eq_countGt_allSrcs]
  have hlen : (paidSites (head :: tail) p.outputs).length ≤ 10 := by
    unfold paidSites
    rw [List.length_range, filter_length, countGt_append]
    unfold exitReadsAbove at budget
    omega
  intro sig ws hwlen hw hp
  let sites := paidSites (head :: tail) p.outputs
  constructor
  · intro j hj k hk hjk heq
    let short := sites.erase j
    have covers : sites.map sig ⊆ short.map sig := by
      intro v hv
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
      by_cases eq : l = j
      · subst l
        exact List.mem_map.mpr ⟨k, (List.mem_erase_of_ne hjk.symm).mpr hk, heq.symm⟩
      · exact List.mem_map.mpr ⟨l, (List.mem_erase_of_ne eq).mpr hl, rfl⟩
    have hspan : ∀ w ∈ ws, InSpan portSpace (short.map sig) w :=
      fun w hwmem => inSpan_mono portSpace _
        (fun g hg => inSpan_mem portSpace _ (covers hg)) (hw w hwmem)
    have hn := pivots_le_length portSpace (short.map sig) ws (fun i v => v i)
      (fun _ => rfl) (fun _ _ _ => rfl) hp hspan
    rw [List.length_map, show short.length = sites.length - 1 from
      List.length_erase_of_mem hj] at hn
    change sites.length ≤ 10 at hlen
    omega
  · intro j hj test hz ha hkill
    cases he : test (sig j) with
    | false => rfl
    | true =>
      have hn := separating_site_adds_one sig _ j hj ws hw hp test hz ha hkill he
      omega

end Matmul4x4.Proofs.PivotSignatureJoin
