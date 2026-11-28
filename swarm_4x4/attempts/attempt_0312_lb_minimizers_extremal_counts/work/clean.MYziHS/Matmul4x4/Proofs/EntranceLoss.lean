import Matmul4x4.Proofs.TwoFinalCuts

namespace Matmul4x4.Proofs.EntranceLoss

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.TwoFinalCuts Classical

/-- High reads of addresses already overwritten in the current interval. -/
noncomputable def localReads (P : Poly → Prop) (S : Nat) : Mem → List Nat → List Inst → Nat
  | _, _, [] => 0
  | m, written, i :: rest =>
    readPredCount P S m ((instSrcs i).filter (fun a => decide (a ∈ written))) +
      match stepInst m 0 i with
      | some (m', _) => localReads P S m' (instDst i :: written) rest
      | none => 0

private theorem one_step {α : Type} (P : Poly → Prop) (S : Nat)
    (m : Mem) (written src : List Nat) (entry : Nat → Option α)
    (h : ∀ a x, entry a = some x →
      ∃ v, memGet m a = some v ∧ a > S ∧ a ∉ written ∧ P v) :
    (myFilterMap entry src).length +
      readPredCount P S m (src.filter (fun a => decide (a ∈ written))) ≤
        readPredCount P S m src := by
  induction src with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    by_cases hw : a ∈ written
    · have he : entry a = none := by
        cases he : entry a with
        | none => rfl
        | some x => exact False.elim ((h a x he).choose_spec.2.2.1 hw)
      simp only [myFilterMap, he, List.filter_cons, decide_eq_true hw, ite_true,
        readPredCount, sumList_cons] at *
      omega
    · simp only [List.filter_cons, decide_eq_false hw, Bool.false_eq_true, ite_false]
      cases he : entry a with
      | none =>
        simp only [myFilterMap, he]
        unfold readPredCount at ih ⊢
        simp only [sumList_cons]
        omega
      | some x =>
        obtain ⟨v, hv, hg, _, hp⟩ := h a x he
        simp only [myFilterMap, he, List.length_cons]
        unfold readPredCount at ih ⊢
        simp only [sumList_cons, hv]
        rw [b2n_decide_pos ⟨hg, hp⟩]
        omega

theorem quadratic_local_loss (S : Nat) (ops : List Inst) (m : Mem) (written : List Nat) :
    (collectSeg2Hyb S m written ops).length + localReads isQNonZero S m written ops ≤
      traceCount isQNonZero S m ops := by
  induction ops generalizing m written with
  | nil => exact Nat.le_refl 0
  | cons i rest ih =>
    have hs : (stepHybReads S written m (instSrcs i)).length +
        readPredCount isQNonZero S m ((instSrcs i).filter (fun a => decide (a ∈ written))) ≤
        readPredCount isQNonZero S m (instSrcs i) := by
      unfold stepHybReads
      apply one_step
      intro a x hx
      cases hm : memGet m a with
      | none => simp [hm] at hx
      | some v =>
        simp only [hm] at hx
        split at hx
        · rename_i ht
          obtain ⟨hg, hn, hq⟩ := of_decide_eq_true ht
          exact ⟨v, rfl, hg, hn, hq⟩
        · contradiction
    simp only [collectSeg2Hyb, List.length_append, localReads, traceCount]
    cases he : stepInst m 0 i with
    | none => simpa [he] using hs
    | some result =>
      obtain ⟨m', c'⟩ := result
      have hn := ih m' (instDst i :: written)
      simp only []
      omega

private theorem linear_step (S : Nat) (m : Mem) (total written src : List Nat)
    (sub : ∀ a ∈ written, a ∈ total) :
    (stepWrQZReads S total written m src).length +
      readPredCount isQZero S m (src.filter (fun a => decide (a ∈ written))) ≤
        wrPredCount S total m src := by
  induction src with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    unfold stepWrQZReads wrPredCount at ih ⊢
    by_cases hw : a ∈ written
    · have ht := sub a hw
      simp only [List.filter_cons, decide_eq_true hw, ite_true]
      unfold readPredCount at ih ⊢
      cases hm : memGet m a with
      | none => simpa [myFilterMap, sumList_cons, hm] using ih
      | some v =>
        have hd : (a > S ∧ a ∈ total ∧ isQZero v) = (a > S ∧ isQZero v) :=
          propext ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ht, h.2⟩⟩
        have hn : ¬ (a > S ∧ a ∈ total ∧ a ∉ written ∧ isQZero v) := fun h => h.2.2.1 hw
        simp only [myFilterMap, sumList_cons, hm, decide_eq_false hn, Bool.false_eq_true,
          ite_false, hd]
        omega
    · simp only [List.filter_cons, decide_eq_false hw, Bool.false_eq_true, ite_false]
      cases hm : memGet m a with
      | none => simpa [myFilterMap, sumList_cons, hm] using ih
      | some v =>
        by_cases h : a > S ∧ a ∈ total ∧ isQZero v
        · have h' : a > S ∧ a ∈ total ∧ a ∉ written ∧ isQZero v :=
            ⟨h.1, h.2.1, hw, h.2.2⟩
          simp only [myFilterMap, sumList_cons, hm, decide_eq_true h', ite_true,
            List.length_cons, b2n_decide_pos h]
          omega
        · have h' : ¬ (a > S ∧ a ∈ total ∧ a ∉ written ∧ isQZero v) :=
            fun x => h ⟨x.1, x.2.1, x.2.2.2⟩
          simpa [myFilterMap, sumList_cons, hm, h, h', b2n] using ih

theorem linear_local_loss (S : Nat) (ops : List Inst) (m : Mem) (total written : List Nat)
    (sub : ∀ a ∈ written, a ∈ total) :
    (collectSeg2WrQZ S m total written ops).length + localReads isQZero S m written ops ≤
      traceWrNonMulQZero S m total ops + traceWrMulQZero S m total ops := by
  induction ops generalizing m total written with
  | nil => exact Nat.le_refl 0
  | cons i rest ih =>
    have hs := linear_step S m total written (instSrcs i) sub
    simp only [collectSeg2WrQZ, List.length_append, localReads, traceWrNonMulQZero, traceWrMulQZero]
    cases he : stepInst m 0 i with
    | none => cases isMulInst i <;> simpa [he] using hs
    | some result =>
      obtain ⟨m', c'⟩ := result
      have hn := ih m' (instDst i :: total) (instDst i :: written) (by
        intro a h
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (sub _ h))
      cases isMulInst i <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- Total high reads of still-original inputs, before collapsing repeated uses. -/
noncomputable def originalReads (S : Nat) (inputs : List Nat) (m : Mem)
    (written : List Nat) (ops : List Inst) : Nat :=
  sumList (fun a => traceUnwNonMulHits a m written ops + traceUnwMulHits a m written ops)
    (inputs.filter (fun a => decide (a > S)))

private noncomputable def originalSlots (S : Nat) (inputs : List Nat) (m : Mem)
    (written : List Nat) (ops : List Inst) : Nat :=
  sumList (fun a => b2n (decide
    (traceUnwNonMulHits a m written ops + traceUnwMulHits a m written ops > 0)))
    (inputs.filter (fun a => decide (a > S)))

/-- Each interval uses one slot per original input, even if it reads that input
    several times. Every use after the first belongs to the loss for this block. -/
noncomputable def originalRepeats (S : Nat) (inputs : List Nat) (m : Mem)
    (written : List Nat) (ops : List Inst) : Nat :=
  originalReads S inputs m written ops - originalSlots S inputs m written ops

private theorem slots_le_reads (S : Nat) (inputs : List Nat) (m : Mem)
    (written : List Nat) (ops : List Inst) :
    originalSlots S inputs m written ops ≤ originalReads S inputs m written ops := by
  unfold originalSlots originalReads
  apply sumList_le
  intro a _
  by_cases hh : traceUnwNonMulHits a m written ops + traceUnwMulHits a m written ops > 0
  · rw [b2n_decide_pos hh]; omega
  · rw [b2n_decide_neg hh]; omega

private theorem original_budget {p : Program} (S : Nat) (pre ops : List Inst)
    {m : Mem} {c : Nat} (hlen : p.inputs.length = 32) (hnd : NoDup p.inputs)
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c)) :
    let w := writtenAfter [] pre
    traceWrNonMulQZero S m w ops + traceWrMulQZero S m w ops +
      originalReads S p.inputs m w ops ≤ traceCount isQZero S m ops := by
  let high := p.inputs.filter (fun a => decide (a > S))
  let w := writtenAfter [] pre
  have hpay := wr_add_unw_le_traceQZero S ops (noDup_filter _ hnd : NoDup high)
    (fun a ha => of_decide_eq_true (mem_filter_imp _ ha).2) m w (by
      intro a ha hn
      rw [runOps_not_dst_eq pre hp (fun h =>
        hn ((mem_writtenAfter_iff [] pre a).mpr (Or.inl h)))]
      obtain ⟨v,hv⟩ := memGet_zip_of_mem_keys
        (show p.inputs.length = (symbolicInputs 4).length from hlen)
        (mem_filter_imp _ ha).1
      exact ⟨v,hv,(initMem_validDeg_and_qZero p.inputs _ _ hv).2⟩)
  have hpart := traceQZero_eq_nonMul_add_mul S ops m
  change traceWrNonMulQZero S m w ops + traceWrMulQZero S m w ops +
    originalReads S p.inputs m w ops ≤ _
  unfold originalReads
  rw [sumList_add]
  omega

theorem linear_entrance_budget {p : Program} (S : Nat) (pre ops : List Inst)
    {m : Mem} {c : Nat} (hlen : p.inputs.length = 32) (hnd : NoDup p.inputs)
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c)) :
    (intervalLinears S p.inputs pre ops m).length + localReads isQZero S m [] ops +
      originalRepeats S p.inputs m (writtenAfter [] pre) ops ≤ traceCount isQZero S m ops := by
  let w := writtenAfter [] pre
  have he := intervalLinears_le S p.inputs pre ops m
  change (intervalLinears S p.inputs pre ops m).length ≤
    originalSlots S p.inputs m w ops + (collectSeg2WrQZ S m w [] ops).length at he
  have hlocal := linear_local_loss S ops m w [] (by simp)
  have hraw := original_budget S pre ops hlen hnd hp
  have hslot := slots_le_reads S p.inputs m w ops
  change _ + originalRepeats S p.inputs m w ops ≤ _
  unfold originalRepeats
  change traceWrNonMulQZero S m w ops + traceWrMulQZero S m w ops +
    originalReads S p.inputs m w ops ≤ _ at hraw
  omega

theorem quadratic_entrance_budget (S : Nat) (ops : List Inst) (m : Mem) :
    (intervalHybrids S m ops).length + localReads isQNonZero S m [] ops ≤
      S + traceCount isQNonZero S m ops := by
  have hlocal := quadratic_local_loss S ops m []
  have he := intervalHybrids_le S m ops
  omega

theorem prefix_entrance_budget {p : Program} (S : Nat) (pre : List Inst)
    (hlen : p.inputs.length = 32) (hnd : NoDup p.inputs) :
    let initial := List.zip p.inputs (symbolicInputs 4)
    prefixInputs S p.inputs pre + localReads isQZero S initial [] pre +
      originalRepeats S p.inputs initial [] pre ≤ traceCount isQZero S initial pre := by
  let initial := List.zip p.inputs (symbolicInputs 4)
  let R := originalReads S p.inputs initial [] pre
  let E := originalSlots S p.inputs initial [] pre
  have hlocal := linear_local_loss S pre initial [] [] (by simp)
  have hraw := original_budget S [] pre hlen hnd (m := initial) (c := 0) (by rfl)
  have hslot := slots_le_reads S p.inputs initial [] pre
  change E + localReads isQZero S initial [] pre + (R - E) ≤ _
  change traceWrNonMulQZero S initial [] pre + traceWrMulQZero S initial [] pre +
    R ≤ traceCount isQZero S initial pre at hraw
  change _ ≤ traceCount isQZero S initial pre
  change E ≤ R at hslot
  omega

private theorem join {m n f : Mem} {c d cf : Nat} {pre tail : List Inst}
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

noncomputable def linearLoss (S : Nat) (inputs : List Nat) (m : Mem)
    (pre ops : List Inst) : Nat :=
  localReads isQZero S m [] ops + originalRepeats S inputs m (writtenAfter [] pre) ops

/-- The three cut inequalities retain local losses in the block that incurred them. -/
def PairBudget (p : Program) (S : Nat) (pre mid tail : List Inst) (m n : Mem) : Prop :=
    let init := List.zip p.inputs (symbolicInputs 4)
    let w₀ := traceCount isQZero S init pre
    let w₁ := traceCount isQZero S m mid
    let w₂ := traceCount isQZero S n tail
    let q₁ := traceCount isQNonZero S m mid
    let q₂ := traceCount isQNonZero S n tail
    let t₀ := unwrittenOutIdxs p.outputs (mid ++ tail)
    let t₁ := intervalTargets S p.outputs mid tail
    let t₂ := intervalTargets S p.outputs tail []
    EntryRank t₀ 0 (S + w₀ - linearLoss S p.inputs init [] pre) ∧
    EntryRank t₁ (S + q₁ - localReads isQNonZero S m [] mid)
      (S + q₁ + w₁ - localReads isQNonZero S m [] mid - linearLoss S p.inputs m pre mid) ∧
    EntryRank t₂ (S + q₂ - localReads isQNonZero S n [] tail)
      (S + q₂ + w₂ - localReads isQNonZero S n [] tail - linearLoss S p.inputs n (pre ++ mid) tail)

/-- The rank budget of each block keeps its own linear and quadratic losses. -/
theorem pair_budgets {p : Program} {m n final : Mem} {c d cf : Nat}
    (S : Nat) (pre mid tail : List Inst) (hlen : p.inputs.length = 32) (hnd : NoDup p.inputs)
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hm : runOps m c mid = some (n,d))
    (ht : runOps n d tail = some (final,cf))
    (hc : collectOutputs final cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    PairBudget p S pre mid tail m n := by
  obtain ⟨r₀,r₁,r₂⟩ := disjoint_entry_ranks S pre mid tail hp hm ht hc
  have l₀ := prefix_entrance_budget (p := p) S pre hlen hnd
  have l₁ := linear_entrance_budget S pre mid hlen hnd hp
  have l₂ := linear_entrance_budget S (pre ++ mid) tail hlen hnd (join hp hm)
  have q₁ := quadratic_entrance_budget S mid m
  have q₂ := quadratic_entrance_budget S tail n
  dsimp only at l₀
  simp only [PairBudget, linearLoss, writtenAfter]
  constructor
  · obtain ⟨e,rs,cs,he,hr,hc,hnr,hnc,hpr,hpc,htot,hbudget⟩ := r₀
    exact ⟨e,rs,cs,he,hr,hc,hnr,hnc,hpr,hpc,htot,by omega⟩
  constructor
  · obtain ⟨e,rs,cs,he,hr,hc,hnr,hnc,hpr,hpc,htot,hbudget⟩ := r₁
    exact ⟨e,rs,cs,by omega,hr,hc,hnr,hnc,hpr,hpc,htot,by omega⟩
  · obtain ⟨e,rs,cs,he,hr,hc,hnr,hnc,hpr,hpc,htot,hbudget⟩ := r₂
    exact ⟨e,rs,cs,by omega,hr,hc,hnr,hnc,hpr,hpc,htot,by omega⟩

/-- Every pair of permanent-write ordinals admits the blockwise inequalities. -/
theorem permanent_pair_budgets (p : Program) (hv : ValidMatmul4x4 p)
    (S a b : Nat) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 16) :
    ∃ pre mid tail m n c d,
      p.ops = pre ++ mid ++ tail ∧
      (unwrittenOutIdxs p.outputs (mid ++ tail)).length = a ∧
      (unwrittenOutIdxs p.outputs tail).length = b ∧
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c) ∧
      runOps m c mid = some (n,d) ∧ PairBudget p S pre mid tail m n := by
  obtain ⟨hlen, _, hnd, f, cf, hr, hc⟩ := unpack_valid p hv
  obtain ⟨pre,mid,tail,he,h₁,h₂⟩ := split_after_permanent_pair p hr hc ha hab hb
  rw [he,List.append_assoc] at hr
  obtain ⟨m,c,hpre,hrest⟩ := runOps_append pre (mid ++ tail) hr
  obtain ⟨n,d,hmid,htail⟩ := runOps_append mid tail hrest
  exact ⟨pre,mid,tail,m,n,c,d,he,h₁,h₂,hpre,hmid,pair_budgets S pre mid tail hlen hnd hpre hmid htail hc⟩

private theorem hit_le_repeat {S a : Nat} {inputs : List Nat} {m : Mem}
    {written : List Nat} {ops : List Inst} (ha : a ∈ inputs) (hS : S < a) :
    traceUnwMulHits a m written ops ≤
      1 + originalRepeats S inputs m written ops := by
  let hits (b : Nat) := traceUnwNonMulHits b m written ops + traceUnwMulHits b m written ops
  let high := inputs.filter (fun b => decide (b > S))
  let indicator (b : Nat) := b2n (decide (hits b > 0))
  have hmem : a ∈ high := List.mem_filter.mpr ⟨ha,decide_eq_true hS⟩
  have hpoint (b) : indicator b ≤ hits b := by
    by_cases h : hits b > 0
    · change b2n (decide (hits b > 0)) ≤ _
      rw [b2n_decide_pos h]; omega
    · change b2n (decide (hits b > 0)) ≤ _
      rw [b2n_decide_neg h]; omega
  have hbudget (xs : List Nat) (ha : a ∈ xs) :
      hits a + sumList indicator xs ≤ 1 + sumList hits xs := by
    induction xs with
    | nil => simp at ha
    | cons b rest ih =>
      simp only [sumList_cons]
      rcases List.mem_cons.mp ha with rfl | hm
      · have htail := sumList_le _ _ rest (fun x _ => hpoint x)
        have hb : indicator a ≤ 1 := by
          change b2n (decide (hits a > 0)) ≤ 1
          cases decide (hits a > 0) <;> decide
        omega
      · have hr := ih hm
        have hb := hpoint b
        omega
  change traceUnwMulHits a m written ops ≤ 1 + (sumList hits high - sumList indicator high)
  have hsum := hbudget high hmem
  have hmul : traceUnwMulHits a m written ops ≤ hits a := by dsimp [hits]; omega
  omega

private theorem written_append (w : List Nat) (xs ys : List Inst) :
    writtenAfter w (xs ++ ys) = writtenAfter (writtenAfter w xs) ys := by
  induction xs generalizing w with
  | nil => rfl
  | cons i xs ih => exact ih (instDst i :: w)

/-- An untouched high input requires four multiplication uses. At most three
    of them can claim an entrance, even when its uses occupy all three blocks. -/
theorem untouched_high_loses_slot {p : Program} (hv : ValidMatmul4x4 p) (S : Nat)
    (u : Fin 32) (hhigh : S < nthDef 0 p.inputs u.val)
    (pre mid tail : List Inst) (he : p.ops = pre ++ mid ++ tail)
    (hclean : traceUnwNonMulHits (nthDef 0 p.inputs u.val)
      (List.zip p.inputs (symbolicInputs 4)) [] p.ops = 0) :
    ∃ m n c d,
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c) ∧
      runOps m c mid = some (n,d) ∧
      1 ≤ originalRepeats S p.inputs (List.zip p.inputs (symbolicInputs 4)) [] pre +
        originalRepeats S p.inputs m (writtenAfter [] pre) mid +
        originalRepeats S p.inputs n (writtenAfter [] (pre ++ mid)) tail := by
  obtain ⟨hlen, _, _, f, cf, hr, hc⟩ := unpack_valid p hv
  let initial := List.zip p.inputs (symbolicInputs 4)
  let a := nthDef 0 p.inputs u.val
  have hmul := unw_input_4read p hlen hr hc u
  change 4 ≤ 4 * traceUnwNonMulHits a initial [] p.ops +
    traceUnwMulHits a initial [] p.ops at hmul
  change traceUnwNonMulHits a initial [] p.ops = 0 at hclean
  rw [hclean,he] at hmul
  rw [he,List.append_assoc] at hr
  obtain ⟨m,c,hp,hr'⟩ := runOps_append pre (mid ++ tail) hr
  obtain ⟨n,d,hm,ht⟩ := runOps_append mid tail hr'
  refine ⟨m,n,c,d,hp,hm,?_⟩
  have h₁ := (traceUnwHits_append pre (mid ++ tail) a [] hp hr').2
  have h₂ := (traceUnwHits_append mid tail a (writtenAfter [] pre) hm ht).2
  have ha : a ∈ p.inputs := nthDef_mem 0 p.inputs u.val (by rw [hlen]; exact u.isLt)
  have r₁ := hit_le_repeat (m := initial) (written := []) (ops := pre) ha hhigh
  have r₂ := hit_le_repeat (m := m) (written := writtenAfter [] pre) (ops := mid) ha hhigh
  have r₃ := hit_le_repeat (m := n) (written := writtenAfter [] (pre ++ mid)) (ops := tail) ha hhigh
  rw [written_append] at r₃ ⊢
  rw [List.append_assoc,h₁,h₂] at hmul
  dsimp only [initial] at hmul r₁
  omega

end Matmul4x4.Proofs.EntranceLoss
