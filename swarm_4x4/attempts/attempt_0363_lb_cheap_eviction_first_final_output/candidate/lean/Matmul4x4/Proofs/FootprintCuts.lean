import Matmul4x4.Proofs.EntranceLoss

namespace Matmul4x4.Proofs.FootprintCuts

open Classical Matmul4x4.Spec
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.FourUse Matmul4x4.Proofs.SpaceTime
open Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.LoomisWhitney
open Matmul4x4.Proofs.TwoFinalCuts Matmul4x4.Proofs.EntranceLoss

/-- Request only outputs finalized by the end of this interval which are
    either produced here or resident in a cheap cell. -/
noncomputable def endpointAddresses (S : Nat) (p : Program) (body suffix : List Inst) :=
  (intervalTargets S p.outputs body suffix).map (fun idx => nthDef 0 p.outputs idx.val)

noncomputable def cheapSlots (S : Nat) (p : Program) (body suffix : List Inst) :=
  (activeCheap S (endpointAddresses S p body suffix) body).length

/-- Imports and surviving cheap exits are counted once in the entry inventory. -/
theorem interval_footprint_rank {p : Program} {m n f : Mem} {c d cf : Nat}
    (S : Nat) (pre body suffix : List Inst)
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hb : runOps m c body = some (n,d))
    (ht : runOps n d suffix = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    let keep := endpointAddresses S p body suffix
    let h := (activeHybrids S keep m body).length
    EntryRank (intervalTargets S p.outputs body suffix)
      h (h + (intervalLinears S p.inputs pre body m).length) := by
  dsimp only
  obtain ⟨e, gs, qs, he, heq, hbudget, hspan, _⟩ :=
    cut_interval_entry_span S (some (endpointAddresses S p body suffix)) p.inputs pre body hp hb
  obtain ⟨hlen, _, hv⟩ := collectOutputs_props p.outputs hc
  obtain ⟨hlen', hpos, _⟩ := noDup_outputs_of_valid hc
  apply entry_rank_of_span _ qs gs (heq.symm ▸ he) (heq.symm ▸ hbudget)
    (noDup_filter _ (noDup_filter _ (noDup_finList 16)))
  intro idx hi
  obtain ⟨ha, hcharge⟩ := List.mem_filter.mp hi
  have hvalue := hv idx.val (by rw [hlen,expectedMatmulOutputs4_len]; exact idx.isLt)
  have habsent : nthDef 0 p.outputs idx.val ∉ suffix.map instDst :=
    of_decide_eq_true (List.mem_filter.mp ha).2
  rw [runOps_not_dst_eq suffix ht habsent] at hvalue
  rw [← expected_quad idx]
  apply hspan _ _ hvalue
  rcases of_decide_eq_true hcharge with hcheap | hw
  · refine Or.inl ⟨?_,hcheap, List.mem_map.mpr ⟨idx, hi, rfl⟩⟩
    apply hpos
    exact nthDef_mem 0 p.outputs idx.val (by rw [hlen']; exact idx.isLt)
  · exact Or.inr hw

private theorem run_join {m n f : Mem} {c d cf : Nat} {pre tail : List Inst}
    (hp : runOps m c pre = some (n,d)) (ht : runOps n d tail = some (f,cf)) :
    runOps m c (pre ++ tail) = some (f,cf) := by
  induction pre generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ := hp
    exact ht
  | cons i pre ih =>
    simp only [List.cons_append, runOps] at hp ⊢
    cases hs : stepInst m c i with
    | none => simp [hs] at hp
    | some next => rw [hs] at hp; exact ih hp

private noncomputable def prefixHit (p : Program) (pre : List Inst) (a : Nat) : Nat :=
  let init := List.zip p.inputs (symbolicInputs 4)
  b2n (decide (traceUnwNonMulHits a init [] pre + traceUnwMulHits a init [] pre > 0))

noncomputable def prefixCheapSlots (S : Nat) (p : Program) (pre : List Inst) : Nat :=
  sumList (prefixHit p pre) (p.inputs.filter (fun a => decide (0 < a ∧ a ≤ S)))

private theorem prefix_input_partition (S : Nat) (p : Program) (pre : List Inst) :
    prefixInputs 0 p.inputs pre = prefixInputs S p.inputs pre + prefixCheapSlots S p pre := by
  let f := prefixHit p pre
  change sumList f (p.inputs.filter (fun a => decide (a > 0))) = _
  change _ = sumList f (p.inputs.filter (fun a => decide (a > S))) +
    sumList f (p.inputs.filter (fun a => decide (0 < a ∧ a ≤ S)))
  generalize p.inputs = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases hS : a > S
    · have hpos : a > 0 := by omega
      have hlow : ¬ (0 < a ∧ a ≤ S) := by omega
      simp only [List.filter_cons, decide_eq_true hpos, decide_eq_true hS,
        decide_eq_false hlow, ite_true, Bool.false_eq_true, ite_false, sumList_cons]
      omega
    · by_cases hpos : a > 0
      · have hlow : 0 < a ∧ a ≤ S := by omega
        simp only [List.filter_cons, decide_eq_true hpos, decide_eq_false hS,
          decide_eq_true hlow, ite_true, Bool.false_eq_true, ite_false, sumList_cons]
        omega
      · have hlow : ¬ (0 < a ∧ a ≤ S) := by omega
        simpa only [List.filter_cons, decide_eq_false hpos, decide_eq_false hS,
          decide_eq_false hlow, Bool.false_eq_true, ite_false] using ih

theorem prefixCheapSlots_le (S : Nat) (p : Program) (pre : List Inst) (hnd : NoDup p.inputs) :
    prefixCheapSlots S p pre ≤ S := by
  let low := p.inputs.filter (fun a => decide (0 < a ∧ a ≤ S))
  have hlen : low.length ≤ S := by
    have hd := countGt_ge_sub S low
      (fun a ha => (of_decide_eq_true (List.mem_filter.mp ha).2).1)
      (noDup_filter _ hnd)
    have hz : countGt S low = 0 := by
      have hh := sumList_le (fun a => b2n (decide (a > S))) (fun _ => 0) low (by
        intro a ha
        have hle := (of_decide_eq_true (List.mem_filter.mp ha).2).2
        rw [b2n_decide_neg (Nat.not_lt.mpr hle)]
        decide)
      rw [sumList_const, Nat.zero_mul] at hh
      exact Nat.eq_zero_of_le_zero hh
    omega
  have hcount := sumList_le (prefixHit p pre) (fun _ => 1) low (by
    intro a _
    dsimp [prefixHit, b2n]
    split <;> decide)
  rw [sumList_const, Nat.one_mul] at hcount
  exact Nat.le_trans hcount hlen

theorem prefix_footprint_budget {p : Program} {m f : Mem} {c cf : Nat}
    (S : Nat) (pre rest : List Inst) (hlen : p.inputs.length = 32) (hnd : NoDup p.inputs)
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (ht : runOps m c rest = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    let init := List.zip p.inputs (symbolicInputs 4)
    EntryRank (unwrittenOutIdxs p.outputs rest) 0
      (prefixCheapSlots S p pre + traceCount isQZero S init pre -
        linearLoss S p.inputs init [] pre) := by
  dsimp only
  obtain ⟨gs, hg, hspan⟩ := seg1_dedup_span 0 p.inputs pre hp
  change gs.length ≤ 0 + prefixInputs 0 p.inputs pre at hg
  rw [prefix_input_partition S] at hg
  have hread := prefix_entrance_budget (p := p) S pre hlen hnd
  dsimp only at hread
  have hbudget : gs.length + ([] : List QuadForm).length ≤
      prefixCheapSlots S p pre + traceCount isQZero S (List.zip p.inputs (symbolicInputs 4)) pre -
        linearLoss S p.inputs (List.zip p.inputs (symbolicInputs 4)) [] pre := by
    dsimp only [linearLoss, writtenAfter, List.length_nil]
    omega
  obtain ⟨hout, _, hv⟩ := collectOutputs_props p.outputs hc
  apply entry_rank_of_span _ [] gs (Nat.le_refl _) hbudget (noDup_filter _ (noDup_finList 16))
  intro idx hi
  have hvalue := hv idx.val (by rw [hout,expectedMatmulOutputs4_len]; exact idx.isLt)
  have ha : nthDef 0 p.outputs idx.val ∉ rest.map instDst :=
    of_decide_eq_true (List.mem_filter.mp hi).2
  rw [runOps_not_dst_eq rest ht ha] at hvalue
  refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
  have hz : qAdd (cOutIdx idx) qZero = cOutIdx idx := by
    funext i j
    exact bxor_false (cOutIdx idx i j)
  rw [hz, ← expected_quad idx]
  exact hspan _ _ hvalue

noncomputable def quadraticSlots (S : Nat) (p : Program) (body suffix : List Inst) (m : Mem) :=
  cheapSlots S p body suffix + traceCount isQNonZero S m body -
    localReads isQNonZero S m [] body

theorem interval_footprint_budget {p : Program} {m n f : Mem} {c d cf : Nat}
    (S : Nat) (pre body suffix : List Inst) (hlen : p.inputs.length = 32) (hnd : NoDup p.inputs)
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hb : runOps m c body = some (n,d))
    (ht : runOps n d suffix = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    let q := quadraticSlots S p body suffix m
    EntryRank (intervalTargets S p.outputs body suffix) q
      (q + traceCount isQZero S m body - linearLoss S p.inputs m pre body) := by
  obtain ⟨e,rs,cs,he,hr,hcs,hnr,hnc,hpr,hpc,htot,hbudget⟩ :=
    interval_footprint_rank S pre body suffix hp hb ht hc
  have hlin := linear_entrance_budget S pre body hlen hnd hp
  have hhy := activeHybrids_le S (endpointAddresses S p body suffix) m body
  have hq := quadratic_local_loss S body m []
  dsimp only [quadraticSlots, cheapSlots, linearLoss, writtenAfter]
  refine ⟨e,rs,cs,by omega,hr,hcs,hnr,hnc,hpr,hpc,htot,by omega⟩

/-- Two permanent-write cuts supply one prefix budget and two independent
    interval budgets, each with its own usable cheap-cell footprint. -/
def FootprintPairBudget (p : Program) (S : Nat) (pre mid tail : List Inst) (m n : Mem) : Prop :=
  let init := List.zip p.inputs (symbolicInputs 4)
  let q₁ := quadraticSlots S p mid tail m
  let q₂ := quadraticSlots S p tail [] n
  EntryRank (unwrittenOutIdxs p.outputs (mid ++ tail)) 0
    (prefixCheapSlots S p pre + traceCount isQZero S init pre - linearLoss S p.inputs init [] pre) ∧
  EntryRank (intervalTargets S p.outputs mid tail) q₁
    (q₁ + traceCount isQZero S m mid - linearLoss S p.inputs m pre mid) ∧
  EntryRank (intervalTargets S p.outputs tail []) q₂
    (q₂ + traceCount isQZero S n tail - linearLoss S p.inputs n (pre ++ mid) tail)

theorem footprint_pair_budgets {p : Program} {m n f : Mem} {c d cf : Nat}
    (S : Nat) (pre mid tail : List Inst) (hlen : p.inputs.length = 32) (hnd : NoDup p.inputs)
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hm : runOps m c mid = some (n,d))
    (ht : runOps n d tail = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    FootprintPairBudget p S pre mid tail m n := by
  have hpref := prefix_footprint_budget S pre (mid ++ tail) hlen hnd hp (run_join hm ht) hc
  exact ⟨hpref, interval_footprint_budget S pre mid tail hlen hnd hp hm ht hc,
    interval_footprint_budget S (pre ++ mid) tail [] hlen hnd (run_join hp hm) ht
      (by simp [runOps]) hc⟩

theorem permanent_footprint_pair_budgets (p : Program) (hv : ValidMatmul4x4 p)
    (S a b : Nat) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 16) :
    ∃ pre mid tail m n c d,
      p.ops = pre ++ mid ++ tail ∧
      (unwrittenOutIdxs p.outputs (mid ++ tail)).length = a ∧
      (unwrittenOutIdxs p.outputs tail).length = b ∧
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c) ∧
      runOps m c mid = some (n,d) ∧ FootprintPairBudget p S pre mid tail m n := by
  obtain ⟨hlen, _, hnd, f, cf, hr, hc⟩ := unpack_valid p hv
  obtain ⟨pre,mid,tail,he,h₁,h₂⟩ := split_after_permanent_pair p hr hc ha hab hb
  rw [he,List.append_assoc] at hr
  obtain ⟨m,c,hpre,hrest⟩ := runOps_append pre (mid ++ tail) hr
  obtain ⟨n,d,hmid,htail⟩ := runOps_append mid tail hrest
  exact ⟨pre,mid,tail,m,n,c,d,he,h₁,h₂,hpre,hmid,
    footprint_pair_budgets S pre mid tail hlen hnd hpre hmid htail hc⟩

/-- Cardinality-only minimum of the interval rank demand over the allowed
    number of entering quadratic directions. -/
def rankFloor (targets quadratics : Nat) : Nat :=
  ((List.range (min targets quadratics + 1)).map
    (fun e => minDimLW (targets - e) + e)).foldr min 32

private theorem fold_min_le_mem {xs : List Nat} {x : Nat} (h : x ∈ xs) :
    xs.foldr min 32 ≤ x := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih h)

theorem rankFloor_le_of_entryRank {targets : List (Fin 16)} {quadratics budget : Nat}
    (hsize : targets.length ≤ 16) (h : EntryRank targets quadratics budget) :
    rankFloor targets.length quadratics ≤ budget := by
  obtain ⟨e,rs,cs,he,hr,hc,_,_,_,_,hcount,hbudget⟩ := h
  have hrect := List.length_filter_le (fun ij : Nat × Nat =>
    (targets.map Fin.val).contains (4 * ij.1 + ij.2)) (rectPairs rs cs)
  rw [rectPairs_len] at hrect
  change (targetPairs targets rs cs).length ≤ _ at hrect
  have hdim := minDimLW_le_rect hr hc (show targets.length - e ≤ 16 by omega)
    (show targets.length - e ≤ rs.length * cs.length by omega)
  let k := min targets.length e
  have hk : k ∈ List.range (min targets.length quadratics + 1) := by
    rw [List.mem_range]
    dsimp [k]
    omega
  have hmem : minDimLW (targets.length-k)+k ∈
      (List.range (min targets.length quadratics + 1)).map
        (fun j => minDimLW (targets.length-j)+j) :=
    List.mem_map.mpr ⟨k,hk,rfl⟩
  have hf := fold_min_le_mem hmem
  have hsub : targets.length - k = targets.length - e := by dsimp [k]; omega
  rw [hsub] at hf
  exact Nat.le_trans hf (by dsimp [k]; omega)

private theorem intervalTargets_len (S : Nat) (p : Program) (body suffix : List Inst) :
    (intervalTargets S p.outputs body suffix).length ≤ 16 := by
  apply Nat.le_trans (List.length_filter_le _ _)
  exact Nat.le_trans (List.length_filter_le _ _) (by simp [length_finList])

private theorem unwrittenOutIdxs_len (p : Program) (ops : List Inst) :
    (unwrittenOutIdxs p.outputs ops).length ≤ 16 :=
  Nat.le_trans (List.length_filter_le _ _) (by simp [length_finList])

/-- Add the three necessary linear read counts across the cut pair. Subtraction
    happens inside each interval so excess slots in one cannot pay another. -/
theorem disjoint_footprint_read_floor {p : Program} {m n f : Mem} {c d cf : Nat}
    (S : Nat) (pre mid tail : List Inst) (hlen : p.inputs.length = 32) (hnd : NoDup p.inputs)
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hm : runOps m c mid = some (n,d))
    (ht : runOps n d tail = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    let init := List.zip p.inputs (symbolicInputs 4)
    let q₁ := quadraticSlots S p mid tail m
    let q₂ := quadraticSlots S p tail [] n
    let l₀ := linearLoss S p.inputs init [] pre
    let l₁ := linearLoss S p.inputs m pre mid
    let l₂ := linearLoss S p.inputs n (pre ++ mid) tail
    let d₀ := rankFloor (unwrittenOutIdxs p.outputs (mid ++ tail)).length 0
    let d₁ := rankFloor (intervalTargets S p.outputs mid tail).length q₁
    let d₂ := rankFloor (intervalTargets S p.outputs tail []).length q₂
    (d₀ + l₀ - prefixCheapSlots S p pre) + (d₁ + l₁ - q₁) + (d₂ + l₂ - q₂) ≤
      traceCount isQZero S init (pre ++ mid ++ tail) := by
  obtain ⟨r₀,r₁,r₂⟩ := footprint_pair_budgets S pre mid tail hlen hnd hp hm ht hc
  have h₀ := rankFloor_le_of_entryRank (unwrittenOutIdxs_len p (mid ++ tail)) r₀
  have h₁ := rankFloor_le_of_entryRank (intervalTargets_len S p mid tail) r₁
  have h₂ := rankFloor_le_of_entryRank (intervalTargets_len S p tail []) r₂
  have l₀ := prefix_entrance_budget (p := p) S pre hlen hnd
  have l₁ := linear_entrance_budget S pre mid hlen hnd hp
  have l₂ := linear_entrance_budget S (pre ++ mid) tail hlen hnd (run_join hp hm)
  dsimp only [linearLoss, writtenAfter] at l₀ ⊢
  rw [List.append_assoc, traceCount_append isQZero S pre (mid ++ tail) hp (run_join hm ht),
    traceCount_append isQZero S mid tail hm ht]
  dsimp only [linearLoss, writtenAfter] at h₀ h₁ h₂ l₁ l₂
  omega

end Matmul4x4.Proofs.FootprintCuts
