import Matmul4x4.Proofs.FourUse

namespace Matmul4x4.Proofs.ReadBands

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse

/-- A counter for one fixed category, restricted to addresses in `(lo, hi]`. -/
def band (counter : Nat → Nat) (lo hi : Nat) : Nat := counter lo - counter hi

theorem reconstruct {counter : Nat → Nat} (hm : ∀ {lo hi : Nat}, lo ≤ hi → counter hi ≤ counter lo)
    {lo hi : Nat} (h : lo ≤ hi) : band counter lo hi + counter hi = counter lo := by
  dsimp only [band]
  exact Nat.sub_add_cancel (hm h)

private theorem quadratic_mono (P : Poly → Prop) {lo hi : Nat} (h : lo ≤ hi)
    (ops : List Inst) : ∀ mem, traceCount P hi mem ops ≤ traceCount P lo mem ops := by
  induction ops with
  | nil => intro _; exact Nat.le_refl 0
  | cons inst rest ih =>
    intro mem
    have hread := readPredCount_mono (P := P) h mem (instSrcs inst)
    simp only [traceCount]
    cases stepInst mem 0 inst with
    | none => simpa using hread
    | some result => exact Nat.add_le_add hread (ih result.1)

private theorem mul_mono {lo hi : Nat} (h : lo ≤ hi) (ops : List Inst) :
    ∀ mem, traceMulQZero hi mem ops ≤ traceMulQZero lo mem ops := by
  induction ops with
  | nil => intro _; exact Nat.le_refl 0
  | cons inst rest ih =>
    intro mem
    have hread := readPredCount_mono (P := isQZero) h mem (instSrcs inst)
    simp only [traceMulQZero]
    cases isMulInst inst <;> cases stepInst mem 0 inst with
    | none => first | exact hread | simp
    | some result => first | exact Nat.add_le_add hread (ih result.1) | simpa using ih result.1

/-- Restrict all three instruction categories to the same address band.
The same counters simultaneously reconstruct any adjacent band. -/
theorem ops_partition {lo hi : Nat} (h : lo ≤ hi) (ops : List Inst)
    {mem finalMem : Mem} {cost finalCost : Nat}
    (hr : runOps mem cost ops = some (finalMem, finalCost)) :
    band (fun s => sumList (fun i => countGt s (instSrcs i)) ops) lo hi =
      band (fun s => traceNonMulQZero s mem ops) lo hi +
      band (fun s => traceMulQZero s mem ops) lo hi +
      band (fun s => traceCount isQNonZero s mem ops) lo hi := by
  have hn := traceNonMulQZero_mono h ops mem
  have hm := mul_mono h ops mem
  have hq := quadratic_mono isQNonZero h ops mem
  have hlo := opsReadsAbove_eq_two_split lo ops hr
  have hhi := opsReadsAbove_eq_two_split hi ops hr
  rw [traceQZero_eq_nonMul_add_mul] at hlo hhi
  dsimp only [band]
  omega


open Classical in
private theorem addrHits_band {lo hi : Nat} (h : lo ≤ hi) (mem : Mem) (srcs : List Nat)
    {addrs : List Nat} (hnd : NoDup addrs) (hgt : ∀ a ∈ addrs, lo < a ∧ a ≤ hi) :
    sumList (fun a => addrQZHits a mem srcs) addrs +
      readPredCount isQZero hi mem srcs ≤ readPredCount isQZero lo mem srcs := by
  induction srcs with
  | nil => simp [addrQZHits, readPredCount, sumList_const]
  | cons a rest ih =>
    have hsingle :
        sumList (fun b => addrQZHits b mem [a]) addrs +
          readPredCount isQZero hi mem [a] ≤ readPredCount isQZero lo mem [a] := by
      by_cases ha : hi < a
      · have hz : sumList (fun b => addrQZHits b mem [a]) addrs = 0 := by
          have hzle := sumList_le (fun b => addrQZHits b mem [a]) (fun _ => 0) addrs (by
            intro b hb
            have hne : a ≠ b := fun e => by have := (hgt b hb).2; omega
            cases hv : memGet mem a <;> simp [addrQZHits, hv, hne])
          simpa [sumList_const] using hzle
        rw [hz, Nat.zero_add]
        exact readPredCount_mono h mem [a]
      · have hz : readPredCount isQZero hi mem [a] = 0 := by
          cases hv : memGet mem a <;> simp [readPredCount, hv, ha]
        rw [hz, Nat.add_zero]
        exact sumList_addrQZHits_le_readPredCount lo mem [a] hnd
          (fun b hb => (hgt b hb).1)
    have haddr : ∀ b, addrQZHits b mem (a :: rest) =
        addrQZHits b mem [a] + addrQZHits b mem rest := by intro b; simp [addrQZHits]
    have hread : ∀ s, readPredCount isQZero s mem (a :: rest) =
        readPredCount isQZero s mem [a] + readPredCount isQZero s mem rest := by
      intro s; simp [readPredCount]
    simp only [haddr, hread, sumList_add]
    omega

/-- Distinct original input addresses in the band consume one separate pure
nonmultiplication read each when they have a read in that category. -/
theorem touched_inputs_le_band {lo hi : Nat} (h : lo ≤ hi) (ops : List Inst)
    {addrs : List Nat} (hnd : NoDup addrs) (hband : ∀ a ∈ addrs, lo < a ∧ a ≤ hi)
    (mem : Mem) (htouch : ∀ a ∈ addrs, 1 ≤ traceNonMulQZHits a mem ops) :
    addrs.length ≤ band (fun s => traceNonMulQZero s mem ops) lo hi := by
  have hsum : ∀ (ops : List Inst) (m : Mem),
      sumList (fun a => traceNonMulQZHits a m ops) addrs + traceNonMulQZero hi m ops ≤
        traceNonMulQZero lo m ops := by
    intro ops
    induction ops with
    | nil => intro m; simp [traceNonMulQZHits, traceNonMulQZero, sumList_const]
    | cons i rest ih =>
      intro m
      have hh := addrHits_band h m (instSrcs i) hnd hband
      simp only [traceNonMulQZHits, traceNonMulQZero]
      cases hm : isMulInst i <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]
      · cases stepInst m 0 i with
        | none => simpa using hh
        | some result =>
          dsimp only []
          rw [sumList_add]
          have ht := ih result.1
          omega
      · cases stepInst m 0 i with
        | none => simp [sumList_const]
        | some result => exact ih result.1
  have ht := sumList_le (fun _ => 1) (fun a => traceNonMulQZHits a mem ops) addrs htouch
  rw [sumList_const, Nat.one_mul] at ht
  dsimp only [band]
  have hc := hsum ops mem
  omega

/-- Four pure multiplication reads per untouched address consume separate band slots. -/
theorem untouched_inputs_le_band {lo hi : Nat} (h : lo ≤ hi) (ops : List Inst)
    {addrs : List Nat} (hnd : NoDup addrs) (hband : ∀ a ∈ addrs, lo < a ∧ a ≤ hi)
    (mem : Mem) (hfour : ∀ a ∈ addrs, 4 ≤ traceMulQZHits a mem ops) :
    4 * addrs.length ≤ band (fun s => traceMulQZero s mem ops) lo hi := by
  have hsum : ∀ (ops : List Inst) (m : Mem),
      sumList (fun a => traceMulQZHits a m ops) addrs + traceMulQZero hi m ops ≤
        traceMulQZero lo m ops := by
    intro ops
    induction ops with
    | nil => intro m; simp [traceMulQZHits, traceMulQZero, sumList_const]
    | cons i rest ih =>
      intro m
      have hh := addrHits_band h m (instSrcs i) hnd hband
      simp only [traceMulQZHits, traceMulQZero]
      cases hm : isMulInst i <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]
      · cases stepInst m 0 i with
        | none => simp [sumList_const]
        | some result => exact ih result.1
      · cases stepInst m 0 i with
        | none => simpa using hh
        | some result =>
          dsimp only []
          rw [sumList_add]
          have ht := ih result.1
          omega
  have ht := sumList_le (fun _ => 4) (fun a => traceMulQZHits a mem ops) addrs hfour
  rw [sumList_const] at ht
  dsimp only [band]
  have hc := hsum ops mem
  omega

/-- An original input without a pure nonmultiplication read requires four
pure multiplication reads at its original address. -/
theorem missed_input_mul_reads (p : Program) (hlen : p.inputs.length = 32)
    {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f, cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (a : Nat) (ha : a ∈ p.inputs)
    (hz : traceNonMulQZHits a (List.zip p.inputs (symbolicInputs 4)) p.ops = 0) :
    4 ≤ traceMulQZHits a (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  obtain ⟨idx, hi, rfl⟩ := exists_nthDef_of_mem 0 p.inputs ha
  let u : Fin 32 := ⟨idx, hlen ▸ hi⟩
  have ha := input_4read_amplification p hlen hr hc u
  dsimp only [u] at ha
  omega

/-- The input split in a band uses the same predicate as the global
missed-direction count. Both classes pay from their own instruction category. -/
theorem input_band (p : Program) (hlen : p.inputs.length = 32) (hnd : NoDup p.inputs)
    {f : Mem} {cf lo hi : Nat} (h : lo ≤ hi)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f, cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let xs := p.inputs.filter (fun a => decide (lo < a ∧ a ≤ hi))
    let miss := fun a => decide (traceNonMulQZHits a m p.ops = 0)
    let u := (xs.filter miss).length
    xs.length ≤ u + band (fun s => traceNonMulQZero s m p.ops) lo hi ∧
      4 * u ≤ band (fun s => traceMulQZero s m p.ops) lo hi := by
  intro m xs miss u
  have nd : NoDup xs := noDup_filter _ hnd
  have bound (a : Nat) (ha : a ∈ xs) : lo < a ∧ a ≤ hi :=
    of_decide_eq_true (mem_filter_imp _ ha).2
  have hs := filter_partition_length miss (fun a => !miss a) xs (fun _ _ => rfl)
  have hn := touched_inputs_le_band h p.ops (noDup_filter (fun a => !miss a) nd)
    (fun a ha => bound a (mem_filter_imp _ ha).1) m (by
      intro a ha
      have hz : traceNonMulQZHits a m p.ops ≠ 0 := by
        simpa [miss] using (mem_filter_imp _ ha).2
      omega)
  have hm := untouched_inputs_le_band h p.ops (noDup_filter miss nd)
    (fun a ha => bound a (mem_filter_imp _ ha).1) m (by
      intro a ha
      obtain ⟨hx, hz⟩ := mem_filter_imp _ ha
      exact missed_input_mul_reads p hlen hr hc a (mem_filter_imp _ hx).1 (of_decide_eq_true hz))
  exact ⟨by dsimp only [u]; omega, hm⟩

end Matmul4x4.Proofs.ReadBands
