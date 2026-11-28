import Matmul4x4.Proofs.ReadBands
import Matmul4x4.Proofs.SmallProductTierCovers
import Matmul4x4.Proofs.ResidentCut

namespace Matmul4x4.Proofs.BandSignature

open Matmul4x4.Spec Pigeonhole TierDecomp SpaceTime FourUse Algebra

private theorem list_nodup {xs : List Nat} (nd : NoDup xs) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih => exact List.nodup_cons.mpr ⟨nd.1, ih nd.2⟩

/-- Pay for the original inputs at addresses 2–4 and above 9 from disjoint
parts of the same nonmultiplication trace. The other addresses allow six inputs. -/
theorem separated_inputs (p : Program) (hlen : p.inputs.length = 32)
    (pos : ∀ a ∈ p.inputs, 1 ≤ a) (unique : NoDup p.inputs) :
    let mem := List.zip p.inputs (symbolicInputs 4)
    let n := fun s => traceNonMulQZero s mem p.ops
    let missed := (p.inputs.filter (fun a => decide (traceNonMulQZHits a mem p.ops = 0))).length
    26 + n 4 ≤ missed + n 1 + n 9 := by
  intro mem n missed
  let miss := fun a => decide (traceNonMulQZHits a mem p.ops = 0)
  let touched := p.inputs.filter (fun a => !(miss a))
  let mid := touched.filter (fun a => decide (1 < a ∧ a ≤ 4))
  let rest := touched.filter (fun a => !(decide (1 < a ∧ a ≤ 4)))
  let high := rest.filter (fun a => decide (9 < a))
  let low := rest.filter (fun a => !(decide (9 < a)))
  have part0 : p.inputs.length = missed + touched.length :=
    filter_partition_length miss (fun a => !(miss a)) p.inputs (fun _ _ => rfl)
  have part1 : touched.length = mid.length + rest.length :=
    filter_partition_length _ _ touched (fun _ _ => rfl)
  have part2 : rest.length = high.length + low.length :=
    filter_partition_length _ _ rest (fun _ _ => rfl)
  have touch (a : Nat) (ha : a ∈ touched) : 1 ≤ traceNonMulQZHits a mem p.ops := by
    have hn := (mem_filter_imp (fun a => !(miss a)) ha).2
    simp only [miss, Bool.not_eq_true', decide_eq_false_iff_not] at hn
    omega
  have nt := noDup_filter (fun a => !(miss a)) unique
  have nr := noDup_filter (fun a => !(decide (1 < a ∧ a ≤ 4))) nt
  have mid_bound := ReadBands.touched_inputs_le_band (lo := 1) (hi := 4) (by decide) p.ops
    (noDup_filter _ nt : NoDup mid)
    (fun a ha => of_decide_eq_true (mem_filter_imp _ ha).2)
    mem (fun a ha => touch a (mem_filter_imp _ ha).1)
  change mid.length ≤ n 1 - n 4 at mid_bound
  have mono : n 4 ≤ n 1 := traceNonMulQZero_mono (by decide) p.ops mem
  have high_sum := sumList_nonMulHits_le 9 p.ops
    (noDup_filter _ nr : NoDup high)
    (fun a ha => of_decide_eq_true (mem_filter_imp _ ha).2) mem
  have high_hits := sumList_le (fun _ : Nat => 1)
    (fun a => traceNonMulQZHits a mem p.ops) high (by
      intro a ha
      exact touch a (mem_filter_imp _ (mem_filter_imp _ ha).1).1)
  rw [sumList_const, Nat.one_mul] at high_hits
  change sumList (fun a => traceNonMulQZHits a mem p.ops) high ≤ n 9 at high_sum
  have low_bound : low.length ≤ 6 := by
    have sub : low ⊆ [1, 5, 6, 7, 8, 9] := by
      intro a ha
      have ⟨hr, hgt⟩ := mem_filter_imp _ ha
      have ⟨ht, hmid⟩ := mem_filter_imp _ hr
      have hp := pos a (mem_filter_imp _ ht).1
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hgt hmid
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have nd : NoDup low := noDup_filter (fun a => !(decide (9 < a))) nr
    exact (list_nodup nd).length_le_of_subset sub
  omega

/-- The extra tier-9 read follows even before any conditional graph exclusion. -/
theorem excludes_signature (p : Program) (hv : ValidMatmul4x4 p) :
    let mem := List.zip p.inputs (symbolicInputs 4)
    let n := fun s => traceNonMulQZero s mem p.ops
    let missed := (p.inputs.filter (fun a => decide (traceNonMulQZHits a mem p.ops = 0))).length
    let products := (collectEssMulWedgesExact mem p.ops p.outputs).length
    missed = 0 → products = 37 → n 0 = 47 → n 1 = 31 → n 4 = 29 →
    cancellationReads mem p.ops = 0 → 40 ≤ opsReadsAbove 9 p + exitReadsAbove 9 p := by
  intro mem n missed products hm hp h0 h1 h4 hcancel
  obtain ⟨hlen, pos, nd, f, cf, run, col⟩ := unpack_valid p hv
  have band := separated_inputs p hlen pos nd
  change 26 + n 4 ≤ missed + n 1 + n 9 at band
  have hn : 24 ≤ n 9 := by omega
  have split9 := opsReadsAbove_eq_two_split 9 p.ops run
  rw [traceQZero_eq_nonMul_add_mul] at split9
  have spill := ResidentCut.exit_or_spill_at 9 (by decide) p run col
  obtain ⟨freq, funique, flen, _, degree⟩ :=
    UntouchedRank.missed_directions_exact_with_length p hlen pos nd run col
  change freq.length = missed at flen
  have hall := (SmallProductTierCovers.at_tier 9 (by decide) p hlen run col freq funique degree).2.2
  change 32 + 2 * SmallProductTierCovers.incidence freq.length products ≤
    freq.length + 2 * (9 + traceMulQZero 9 mem p.ops + n 0 + cancellationReads mem p.ops) +
      4 * products at hall
  rw [flen, hm, hp, h0, hcancel] at hall
  have incidence : SmallProductTierCovers.incidence 0 37 = 122 := by decide
  rw [incidence] at hall
  unfold opsReadsAbove
  dsimp only [mem, n] at hn hall split9
  omega

end Matmul4x4.Proofs.BandSignature
#print axioms Matmul4x4.Proofs.BandSignature.excludes_signature
