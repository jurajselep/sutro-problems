import Matmul4x4.Proofs.Component449

namespace Matmul4x4.Proofs.AddressLayerDual
open Matmul4x4.Spec Pigeonhole TierDecomp CutwidthM1 Algebra SpaceTime FourUse

/-- One unit of price for every square threshold crossed, capped after tier seven. -/
def thresholds : List Nat := [0, 1, 4, 9, 16, 25, 36]

def price (a : Nat) : Nat :=
  sumList (fun s => b2n (decide (a > s))) thresholds

def reads (s : Nat) (p : Program) : Nat := opsReadsAbove s p + exitReadsAbove s p

private theorem price_eq (a : Nat) :
    price a = tierContribution a + b2n (decide (a > 36)) := by
  simp only [price, thresholds, tierContribution, sumList_cons, sumList_nil]
  omega

private theorem price_le_cost (a : Nat) (ha : 1 ≤ a) : price a ≤ addrCost a := by
  rw [price_eq]
  by_cases high : a > 36
  · rw [b2n_decide_pos high]
    have hc := addrCost_gt_of_gt_sq (a := a) (k := 6) (by decide) high
    unfold tierContribution
    have h0 := b2n_le_one (decide (a > 0))
    have h1 := b2n_le_one (decide (a > 1))
    have h4 := b2n_le_one (decide (a > 4))
    have h9 := b2n_le_one (decide (a > 9))
    have h16 := b2n_le_one (decide (a > 16))
    have h25 := b2n_le_one (decide (a > 25))
    omega
  · simpa [b2n_decide_neg high] using tierContribution_le_addrCost ha

private theorem sum_thresholds (xs : List Nat) :
    sumList (fun s => countGt s xs) thresholds = sumList price xs := by
  unfold price countGt
  generalize thresholds = ss
  induction ss with
  | nil =>
    simpa using (sumList_const 0 xs).symm
  | cons s ss ih =>
    rw [sumList_cons, ih]
    exact (sumList_add _ _ xs).symm

private theorem all_sources_cost (ops : List Inst) :
    sumList addrCost (allSrcs ops) = sumList instReadCost ops := by
  induction ops with
  | nil => rfl
  | cons i ops ih =>
    rw [allSrcs, sumList_append, ih, sumList_cons, instReadCost_eq_sumList]

private theorem all_reads_tier_cost (p : Program) (hv : ValidMatmul4x4 p) :
    sumList (fun s => reads s p) thresholds ≤ p.cost := by
  obtain ⟨_, _, _, _, _, run, col⟩ := unpack_valid p hv
  have out := (collectOutputs_props p.outputs col).2.1
  have charge : sumList (fun s => reads s p) thresholds =
      sumList price (allSrcs p.ops ++ p.outputs) := by
    rw [← sum_thresholds]
    apply congrArg (fun f : Nat → Nat => sumList f thresholds)
    funext s
    rw [countGt_append, ← sumList_ops_eq_countGt_allSrcs]
    rfl
  rw [charge]
  have le := sumList_le price addrCost (allSrcs p.ops ++ p.outputs) (by
    intro a ha
    apply price_le_cost
    rcases List.mem_append.mp ha with hs | hs
    · exact allSrcs_pos_of_runOps p.ops run a hs
    · exact out a hs)
  rw [sumList_append addrCost, all_sources_cost, sumList_append price] at le
  rw [sumList_append price]
  unfold Program.cost
  rw [foldl_add_eq_sumList, foldl_add_eq_sumList]
  omega

/-- The fixed dual has reward six per live address. The discounts on exact
    bands are 5, 4, 3, 2, 1, 0, 0, with capacity charge
    5*1 + 4*3 + 3*5 + 2*7 + 1*9 = 55.
    The proof uses the telescoped prefix capacities 1, 4, 9, 16, 25. -/
theorem cut_price (p : Program) (post : List Inst) {m f : Mem} {c cf : Nat}
    (run : runOps m c post = some (f, cf)) (out : ∀ a ∈ p.outputs, 1 ≤ a) :
    6 * (liveTau post p.outputs).length + countGt 36 (allSrcs post ++ p.outputs) ≤
      55 + sumList price (allSrcs post ++ p.outputs) := by
  have h0 := suffix_exit_reads_ge 0 p post run out
  have h1 := suffix_exit_reads_ge 1 p post run out
  have h4 := suffix_exit_reads_ge 4 p post run out
  have h9 := suffix_exit_reads_ge 9 p post run out
  have h16 := suffix_exit_reads_ge 16 p post run out
  have h25 := suffix_exit_reads_ge 25 p post run out
  rw [← sum_thresholds]
  simp only [thresholds, sumList_cons, sumList_nil, countGt_append]
  unfold exitReadsAbove at *
  omega

/-- The shallow component floor and two address-capacity cuts leave a combined
    deep-read budget. Reading above address 36 contributes an additional unit. -/
theorem cost_with_layer_slack (p : Program) (hv : ValidMatmul4x4 p) :
    420 + reads 16 p + reads 25 p + reads 36 p ≤ p.cost := by
  obtain ⟨_, _, _, _, _, _, col⟩ := unpack_valid p hv
  obtain ⟨len, pos, nd⟩ := noDup_outputs_of_valid col
  have e0 := countGt_ge_sub 0 p.outputs pos nd
  have e1 := countGt_ge_sub 1 p.outputs pos nd
  have base := Component449.shallow_ge_389 p hv
  have cost := all_reads_tier_cost p hv
  simp only [thresholds, sumList_cons, sumList_nil] at cost
  simp only [reads, exitReadsAbove, Floor449Tiers.shallow] at *
  omega

/-- One rank-loss boundary works simultaneously for the suffix price and both
    expensive-layer prefix charges. The second cost bound uses the same cut
    for both capacities, retaining any extra live address twice. -/
theorem program_dual (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ pre i tail, p.ops = pre ++ i :: tail ∧
      36 ≤ (liveTau (i :: tail) p.outputs).length + (if isMulInst i then 1 else 0) ∧
      6 * (liveTau (i :: tail) p.outputs).length +
        countGt 36 (allSrcs (i :: tail) ++ p.outputs) ≤
          55 + sumList price (allSrcs (i :: tail) ++ p.outputs) ∧
      450 + countGt 25 (allSrcs pre) + reads 36 p ≤ p.cost ∧
      379 + 2 * (liveTau (i :: tail) p.outputs).length +
        countGt 16 (allSrcs pre) + countGt 25 (allSrcs pre) + reads 36 p ≤ p.cost := by
  obtain ⟨pre, i, tail, m, c, _, _, f, cf, eq, _, step, run, _, _, width⟩ :=
    RankLossResult.rank_loss_live_with_pivot p hv
  have post : runOps m c (i :: tail) = some (f, cf) := by
    simpa only [runOps, step] using run
  obtain ⟨ins, _, nd, _, _, whole, col⟩ := unpack_valid p hv
  have out := (collectOutputs_props p.outputs col).2.1
  have live : 35 ≤ (liveTau (i :: tail) p.outputs).length := by
    split at width <;> omega
  have high := suffix_exit_reads_ge 25 p (i :: tail) post out
  have middle := suffix_exit_reads_ge 16 p (i :: tail) post out
  have arrival := cutwidth_tier16_ge_20 p ins nd whole col
  have base := cost_with_layer_slack p hv
  have split (s : Nat) : opsReadsAbove s p =
      countGt s (allSrcs pre) + countGt s (allSrcs (i :: tail)) := by
    simp only [opsReadsAbove, eq, sumList_append, sumList_ops_eq_countGt_allSrcs]
  have split16 := split 16
  have split25 := split 25
  refine ⟨pre, i, tail, eq, width, cut_price p (i :: tail) post out, ?_, ?_⟩ <;>
    unfold reads at base ⊢ <;> omega

theorem cost_ge_450 (p : Program) (hv : ValidMatmul4x4 p) : 450 ≤ p.cost := by
  obtain ⟨_, _, _, _, _, _, budget, _⟩ := program_dual p hv
  omega

private theorem count_high_eq (s : Nat) (xs : List Nat) :
    countGt s xs = (xs.filter (fun a => decide (a > s))).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a > s <;> simp [countGt, ← ih, h, b2n, Nat.add_comm]

private theorem count_high_mono (s : Nat) (xs ys : List Nat)
    (nd : NoDup xs) (sub : ∀ a ∈ xs, a ∈ ys) : countGt s xs ≤ countGt s ys := by
  calc
    countGt s xs ≤ countGt s (dedupNat ys) := by
      simp only [count_high_eq]
      apply noDup_sublist_le 0 (noDup_filter _ nd)
      intro a ha
      have h := mem_filter_imp _ ha
      exact mem_filter_of _ ((mem_dedupNat _).mpr (sub a h.1)) h.2
    _ ≤ countGt s ys := countGt_dedupNat_le s ys

private theorem all_cheap_live (p : Program) (post : List Inst) {m f : Mem} {c cf : Nat}
    (run : runOps m c post = some (f, cf)) (out : ∀ a ∈ p.outputs, 1 ≤ a)
    (width : 35 ≤ (liveTau post p.outputs).length)
    (high : countGt 25 (allSrcs post ++ p.outputs) ≤ 10) :
    ∀ a, 1 ≤ a → a ≤ 25 → a ∈ liveTau post p.outputs := by
  let live := liveTau post p.outputs
  have nd : NoDup live := noDup_dedupNat _
  have sub (a : Nat) (ha : a ∈ live) : a ∈ allSrcs post ++ p.outputs :=
    liveAt_sub_allSrcs_append_outs post p.outputs ((mem_dedupNat _).mp ha)
  have pos (a : Nat) (ha : a ∈ live) : 1 ≤ a := by
    rcases List.mem_append.mp (sub a ha) with h | h
    · exact allSrcs_pos_of_runOps post run a h
    · exact out a h
  have bound := count_high_mono 25 live _ nd sub
  intro a ha hcheap
  apply Classical.byContradiction
  intro missing
  have nd' : NoDup (a :: live) := ⟨missing, nd⟩
  have pos' : ∀ b ∈ a :: live, 1 ≤ b := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact pos b hb
  have extra := countGt_ge_sub 25 (a :: live) pos' nd'
  have eq : countGt 25 (a :: live) = countGt 25 live := by
    simpa [countGt] using b2n_decide_neg (show ¬ a > 25 by omega)
  rw [eq, List.length_cons] at extra
  change 35 ≤ live.length at width
  omega

/-- Equality leaves exactly one read above 16 beyond the rank-cut floor,
    and none above 25. Any non-multiplication pivot would cost at least 451. -/
theorem saturation_at_450 (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 450) :
    reads 16 p = 20 ∧ reads 25 p = 10 ∧ reads 36 p = 0 ∧
    ∃ pre i tail, p.ops = pre ++ i :: tail ∧ isMulInst i = true ∧
      (liveTau (i :: tail) p.outputs).length = 35 ∧
      countGt 16 (allSrcs pre) ≤ 1 ∧ countGt 25 (allSrcs pre) = 0 ∧
      ∀ a, 1 ≤ a → a ≤ 25 → a ∈ liveTau (i :: tail) p.outputs := by
  obtain ⟨ins, _, nd, _, _, run, col⟩ := unpack_valid p hv
  have r16 : 20 ≤ reads 16 p := cutwidth_tier16_ge_20 p ins nd run col
  have r25 : 10 ≤ reads 25 p := RankLossResult.rank_loss_reads p hv 25
  have base := cost_with_layer_slack p hv
  obtain ⟨pre, i, tail, eq, width, _, high, both⟩ := program_dual p hv
  have mul : isMulInst i = true := by
    cases hi : isMulInst i <;> simp [hi] at width ⊢ <;> omega
  simp only [mul, ite_true] at width
  have h25 : reads 25 p = 10 := by omega
  refine ⟨by omega, h25, by omega, pre, i, tail, eq, mul, by omega, by omega, by omega, ?_⟩
  rw [eq] at run
  obtain ⟨_, _, _, post⟩ := LoomisWhitney.runOps_append pre (i :: tail) run
  apply all_cheap_live p (i :: tail) post (collectOutputs_props p.outputs col).2.1 (by omega)
  simp only [reads, opsReadsAbove, eq, sumList_append, sumList_ops_eq_countGt_allSrcs,
    exitReadsAbove] at h25
  rw [countGt_append]
  omega

end Matmul4x4.Proofs.AddressLayerDual
