import Matmul4x4.LowerBound

namespace Matmul4x4.Proofs.PivotFirstReads

open Spec Pigeonhole Algebra SpaceTime FourUse TierDecomp CutwidthM1 SuffixTrace
open LowerBound LoomisWhitney

private theorem count_filter (S : Nat) (xs : List Nat) :
    countGt S xs = (xs.filter fun a => decide (S<a)).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change b2n (decide (S<a)) + countGt S xs = _
    by_cases h : S<a <;> simp [h,b2n,ih] <;> omega

private theorem dedup_sublist (xs : List Nat) : (dedupNat xs).Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons x xs ih =>
    by_cases h : x∈xs
    · simpa [dedupNat,h] using ih.cons x
    · simpa [dedupNat,h] using ih.cons_cons x

private theorem nodup_list (xs : List Nat) (h : NoDup xs) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih => exact List.nodup_cons.mpr ⟨h.1,ih h.2⟩

private theorem count_mono (S : Nat) (xs ys : List Nat) (nd : NoDup xs)
    (sub : ∀ a ∈ xs, a ∈ ys) : countGt S xs ≤ countGt S ys := by
  have h := noDup_sublist_le 0 (noDup_filter (fun a => decide (S<a)) nd)
    (ys := ys.filter fun a => decide (S<a)) (fun a ha =>
      List.mem_filter.mpr ⟨sub a (List.mem_filter.mp ha).1, (List.mem_filter.mp ha).2⟩)
  simpa only [count_filter] using h

private theorem read_inputs (p : Program) (pre : List Inst) (hin : p.inputs.length = 32)
    (nd : NoDup p.inputs) :
    ∃ xs : List Nat, NoDup xs ∧ xs.length + (unreadIdxs p.inputs pre).length = 32 ∧
      ∀ x ∈ xs, x ∈ p.inputs ∧ x ∈ allSrcs pre := by
  let readIdxs := (finList 32).filter (fun u => decide (nthDef 0 p.inputs u.val ∈ allSrcs pre))
  have part := filter_partition_length
    (fun (u : Fin 32) => decide (nthDef 0 p.inputs u.val ∈ allSrcs pre))
    (fun u => decide (nthDef 0 p.inputs u.val ∉ allSrcs pre))
    (finList 32) (fun u _ => by by_cases h : nthDef 0 p.inputs u.val ∈ allSrcs pre <;> simp [h])
  rw [length_finList] at part
  refine ⟨readIdxs.map (fun u => nthDef 0 p.inputs u.val),
    noDup_map_inputs hin nd _ (noDup_filter _ (noDup_finList _)), ?_, ?_⟩
  · simpa only [List.length_map, readIdxs, unreadIdxs] using part.symm
  · intro a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    exact ⟨nthDef_mem 0 p.inputs u.val (by rw [hin]; exact u.isLt),
      of_decide_eq_true (List.mem_filter.mp hu).2⟩

/-- The prefix at the last-unread cut spends its entire high read quota
on original input addresses, with a single occurrence at each address. -/
theorem last_unread_prefix (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 449) :
    ∃ pre post, p.ops = pre ++ post ∧
      (unreadIdxs p.inputs pre).length ≤ 2 ∧ 14 ≤ countGt 16 (allSrcs pre) ∧
      ((allSrcs pre).filter (fun a => decide (16<a))).Nodup ∧
      ∀ a ∈ allSrcs pre, 16<a → a ∈ p.inputs := by
  obtain ⟨hin, _, nd, f, cf, run, col⟩ := unpack_valid p hv
  obtain ⟨pre,post,eq,unread⟩ := exists_unread_m1_split p hin nd run col
  rw [eq] at run
  obtain ⟨mem,c,rpre,rpost⟩ := LoomisWhitney.runOps_append pre post run
  have live := liveTau_len_ge_add_20 p pre post hin nd rpre rpost col unread
  have sfx := suffix_exit_reads_ge 16 p post rpost (collectOutputs_props p.outputs col).2.1
  have total := (Floor449Tiers.at_floor p hv cap).2.2.2.1
  rw [opsReadsAbove,eq,sumList_append,sumList_ops_eq_countGt_allSrcs,
    sumList_ops_eq_countGt_allSrcs] at total
  obtain ⟨xs,xnd,xlen,xsub⟩ := read_inputs p pre hin nd
  have cmin := countGt_ge_sub 16 xs (fun a ha =>
    allSrcs_pos_of_runOps pre rpre a (xsub a ha).2) xnd
  have cmax := count_mono 16 xs (allSrcs pre) xnd (fun a ha => (xsub a ha).2)
  have exactCount : countGt 16 xs = countGt 16 (allSrcs pre) := by omega
  have len_eq : (xs.filter (fun a => decide (16<a))).length =
      ((allSrcs pre).filter (fun a => decide (16<a))).length := by
    simpa only [count_filter] using exactCount
  have sub : ∀ a ∈ xs.filter (fun a => decide (16<a)),
      a ∈ (allSrcs pre).filter (fun a => decide (16<a)) := fun a ha =>
    List.mem_filter.mpr ⟨(xsub a (List.mem_filter.mp ha).1).2, (List.mem_filter.mp ha).2⟩
  let src := (allSrcs pre).filter (fun a => decide (16<a))
  let orig := xs.filter (fun a => decide (16<a))
  have le := noDup_sublist_le 0 (noDup_filter (fun a => decide (16<a)) xnd)
    (ys := dedupNat src) (fun a ha => (mem_dedupNat _).mpr (sub a ha))
  have ds := dedup_sublist src
  have same : dedupNat src = src := ds.eq_of_length (by
    change orig.length ≤ (dedupNat src).length at le
    change orig.length = src.length at len_eq
    have := ds.length_le
    omega)
  have unique : NoDup src := same ▸ noDup_dedupNat src
  refine ⟨pre,post,eq,by omega,by omega,nodup_list src unique,?_⟩
  intro a ha big
  have inSrc : a ∈ src := List.mem_filter.mpr ⟨ha,decide_eq_true big⟩
  by_cases found : a ∈ orig
  · exact (xsub a (List.mem_filter.mp found).1).1
  · have larger := noDup_sublist_le 0 (show NoDup (a::orig) from
      ⟨found,noDup_filter _ xnd⟩) (ys := src) (fun b hb => by
        rcases List.mem_cons.mp hb with rfl|hb
        · exact inSrc
        · exact sub b hb)
    change orig.length = src.length at len_eq
    simp only [List.length_cons] at larger
    omega


private theorem linear_dst {u : Fin 32} {m n : Mem} {c k : Nat} {i : Inst}
    (step : stepInst m c i = some (n,k))
    (deg : ∀ a v, memGet m a = some v → ValidDeg v)
    (src : ∀ a ∈ instSrcs i, ∀ v, memGet m a = some v → lOfPoly v u = false) :
    ∀ v, memGet n (instDst i) = some v → lOfPoly v u = false := by
  cases i with
  | copy d a =>
    obtain ⟨x,hx,rfl⟩ := stepInst_copy_inv step
    intro v hv
    simp only [instDst,memGet_memSet_eq,Option.some.injEq] at hv
    exact hv ▸ src a (by simp [instSrcs]) x hx
  | add d a b =>
    obtain ⟨x,y,hx,hy,rfl⟩ := stepInst_add_inv step
    intro v hv
    simp only [instDst,memGet_memSet_eq,Option.some.injEq] at hv
    rw [←hv,lOfPoly_polyAdd]
    simp [vAdd,bxor,src a (by simp [instSrcs]) x hx,src b (by simp [instSrcs]) y hy]
  | sub d a b =>
    obtain ⟨x,y,hx,hy,rfl⟩ := stepInst_sub_inv step
    intro v hv
    simp only [instDst,memGet_memSet_eq,Option.some.injEq] at hv
    rw [←hv,lOfPoly_polySub]
    simp [vAdd,bxor,src a (by simp [instSrcs]) x hx,src b (by simp [instSrcs]) y hy]
  | mul d a b =>
    obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := stepInst_mul_inv step
    intro v hv
    simp only [instDst,memGet_memSet_eq,Option.some.injEq] at hv
    rw [←hv,(polyMulChecked_props (deg a x hx) (deg b y hy) hz).2.1]
    rfl

private theorem pureReads_zero_of_live {u : Fin 32} (ops : List Inst)
    (outs : List Nat) {m f : Mem} {c k : Nat} (run : runOps m c ops = some (f,k))
    (deg : ∀ a v, memGet m a = some v → ValidDeg v)
    (live : ∀ a ∈ liveAt ops outs, ∀ v, memGet m a = some v → lOfPoly v u = false) :
    ∀ l ∈ pureReads m ops, l u = false := by
  induction ops generalizing m c with
  | nil => simp [pureReads]
  | cons i rest ih =>
    simp only [runOps] at run
    cases h : stepInst m c i with
    | none => simp [h] at run
    | some pair =>
      obtain ⟨n,j⟩ := pair
      simp only [h] at run
      have src (a) (ha : a∈instSrcs i) := live a (mem_liveAt_of_src rest outs ha)
      rw [pureReads_cons h]
      intro l hl
      rcases List.mem_append.mp hl with hl|hl
      · obtain ⟨a,v,ha,hv,_,rfl⟩ := stepPure_iff.mp hl
        exact src a ha v hv
      · apply ih run (stepInst_preserves_validDeg deg h) _ l hl
        intro a ha v hv
        by_cases eq : a = instDst i
        · subst a
          exact linear_dst h deg src v hv
        · exact live a (mem_liveAt_of_ne_dst rest outs ha eq) v
            ((stepInst_other_eq h eq).symm ▸ hv)

private theorem unread_pure {u : Fin 32} (p : Program) (pre : List Inst)
    (hin : p.inputs.length = 32) (quiet : nthDef 0 p.inputs u.val ∉ allSrcs pre)
    {m : Mem} {c : Nat} (run : runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c)) :
    ∀ l ∈ pureReads (p.inputs.zip (symbolicInputs 4)) pre, l u = false := by
  intro l hl
  obtain ⟨front,i,tail,n,j,a,v,eq,rf,ha,hv,_,rfl⟩ := reads_source run hl
  have noFront : nthDef 0 p.inputs u.val ∉ allSrcs front := by
    intro hit
    apply quiet
    rw [eq,allSrcs_append]
    exact List.mem_append_left _ hit
  have other : a ≠ nthDef 0 p.inputs u.val := by
    intro same
    apply quiet
    rw [←same,eq,allSrcs_append]
    exact List.mem_append_right _ (List.mem_append_left _ ha)
  exact (noVar_ops1_trace u _ front noFront rf
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
    (fun a h v hv => noVar_initMem_ne hin u h hv)).1 a other v hv |>.1

/-- An original input read for the first time at a multiplication must
remain live after that operation. One product cannot supply its four
independent output contractions. -/
theorem unread_input_survives_mul (p : Program) (hv : ValidMatmul4x4 p)
    (pre tail : List Inst) (d a b : Nat) (split : p.ops = pre ++ .mul d a b :: tail)
    (u : Fin 32) (quiet : nthDef 0 p.inputs u.val ∉ allSrcs pre) :
    nthDef 0 p.inputs u.val ∈ liveAt tail p.outputs ∧ nthDef 0 p.inputs u.val ≠ d := by
  obtain ⟨hin,_,_,f,cf,run,_⟩ := unpack_valid p hv
  rw [split] at run
  obtain ⟨m,c,rpre,rpost⟩ := LoomisWhitney.runOps_append pre _ run
  simp only [runOps] at rpost
  cases h : stepInst m c (.mul d a b) with
  | none => simp [h] at rpost
  | some pair =>
    obtain ⟨n,j⟩ := pair
    simp only [h] at rpost
    let home := nthDef 0 p.inputs u.val
    have init (a) (v) (h : memGet (p.inputs.zip (symbolicInputs 4)) a = some v) :=
      (initMem_validDeg_and_qZero p.inputs a v h).1
    have deg := runOps_preserves_validDeg pre rpre init
    have noOther := (noVar_ops1_trace u home pre quiet rpre init
      (fun a h v hv => noVar_initMem_ne hin u h hv)).1
    apply Classical.byContradiction
    intro failure
    have noneLive : ∀ k ∈ liveAt tail p.outputs, ∀ v, memGet n k = some v →
        lOfPoly v u = false := by
      intro k hk v hkv
      by_cases eq : k=d
      · subst k
        obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := stepInst_mul_inv h
        simp only [memGet_memSet_eq,Option.some.injEq] at hkv
        rw [←hkv,(polyMulChecked_props (deg a x hx) (deg b y hy) hz).2.1]
        rfl
      · have other : k ≠ home := fun e => failure ⟨by change home ∈ _; rw [←e]; exact hk,by change home ≠ d; rw [←e]; exact eq⟩
        rw [stepInst_other_eq h eq] at hkv
        exact (noOther k other v hkv).1
    have kill := pureReads_zero_of_live tail p.outputs rpost
      (stepInst_preserves_validDeg deg h) noneLive
    obtain ⟨front,_,charge,pure⟩ := CutMatching.singleton_prefix_charge p hv pre tail _
      split rpre h rpost u kill
    have empty : front.filter (hasU u) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro w hw
      obtain ⟨mem,hit⟩ := List.mem_filter.mp hw
      obtain ⟨hl,hr⟩ := pure w mem
      simp [hasU,unread_pure p pre hin quiet rpre _ hl,unread_pure p pre hin quiet rpre _ hr] at hit
    simp [empty] at charge


private theorem high_mem_count {a : Nat} (xs : List Nat) (mem : a∈xs) (hi : 16<a) :
    1 ≤ countGt 16 xs := by
  rw [count_filter]
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨mem,decide_eq_true hi⟩)

private theorem pivot_within_last_unread (p : Program) (pre tail late post : List Inst)
    (d a b : Nat) (hp : p.ops = pre ++ .mul d a b :: tail) (hl : p.ops = late ++ post)
    (small : countGt 16 (allSrcs pre) ≤ 1) (big : 14 ≤ countGt 16 (allSrcs late)) :
    (pre ++ [Inst.mul d a b]).IsPrefix late := by
  have left : (pre ++ [Inst.mul d a b]).IsPrefix p.ops :=
    ⟨tail, by simpa [List.append_assoc] using hp.symm⟩
  have right : late.IsPrefix p.ops := ⟨post,hl.symm⟩
  apply List.prefix_of_prefix_length_le left right
  apply Nat.le_of_not_gt
  intro gt
  obtain ⟨rest,eq⟩ := List.prefix_of_prefix_length_le right left (Nat.le_of_lt gt)
  have charge : countGt 16 (allSrcs (pre ++ [Inst.mul d a b])) ≤ 3 := by
    rw [allSrcs_append,countGt_append]
    have ha := b2n_le_one (decide (16<a))
    have hb := b2n_le_one (decide (16<b))
    change countGt 16 (allSrcs pre) + (b2n (decide (16<a)) + (b2n (decide (16<b)) + 0)) ≤ 3
    omega
  rw [←eq,allSrcs_append,countGt_append] at charge
  omega

/-- A cost-449 rank-loss pivot overwrites a cell in 1–16. Every high
pivot operand is a first read of an original input and its original value
must be read later. The two operand occurrences share this single budget. -/
theorem cap449_pivot_first_reads (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 449) :
    ∃ pre tail d a b, p.ops = pre ++ .mul d a b :: tail ∧
      d ∈ liveAt tail p.outputs ∧ (d=a ∨ d=b) ∧ 1≤d ∧ d≤16 ∧
      countGt 25 (allSrcs pre)=0 ∧ countGt 16 (allSrcs pre)≤1 ∧
      ∀ x ∈ [a,b], 16<x → x∈p.inputs ∧ x∉allSrcs pre ∧
        x∈liveAt tail p.outputs ∧ x≠d := by
  obtain ⟨pre,tail,d,a,b,hp,dlive,operand,pos,_,hi,mid⟩ :=
    cap449_pivot_tier_tradeoff p hv cap
  obtain ⟨late,post,hl,_,large,unique,orig⟩ := last_unread_prefix p hv cap
  have small : countGt 16 (allSrcs pre) ≤ 1 := by omega
  obtain ⟨bridge,eq⟩ := pivot_within_last_unread p pre tail late post d a b hp hl small large
  rw [←eq,List.append_assoc,allSrcs_append,List.filter_append] at unique
  have get (x : Nat) (mem : x∈[a,b]) (high : 16<x) :
      x∈p.inputs ∧ x∉allSrcs pre ∧ x∈liveAt tail p.outputs ∧ x≠d := by
    have suffix : x ∈ allSrcs ([Inst.mul d a b] ++ bridge) := by
      rw [allSrcs_append]
      exact List.mem_append_left _ (by simpa [allSrcs,instSrcs] using mem)
    have later : x∈allSrcs late := by
      rw [←eq,List.append_assoc,allSrcs_append]
      exact List.mem_append_right _ suffix
    have input := orig x later high
    have quiet : x∉allSrcs pre := by
      intro old
      exact (List.nodup_append.mp unique).2.2 x
        (List.mem_filter.mpr ⟨old,decide_eq_true high⟩) x
        (List.mem_filter.mpr ⟨suffix,decide_eq_true high⟩) rfl
    obtain ⟨hin,_,_,_,_,_,_⟩ := unpack_valid p hv
    obtain ⟨j,hj,rfl⟩ := exists_nthDef_of_mem 0 p.inputs input
    rw [hin] at hj
    exact ⟨input,quiet,unread_input_survives_mul p hv pre tail d a b hp ⟨j,hj⟩ quiet⟩
  have low : d≤16 := by
    apply Nat.le_of_not_gt
    intro h
    exact (get d (by simpa using operand) h).2.2.2 rfl
  exact ⟨pre,tail,d,a,b,hp,dlive,operand,pos,low,hi,small,get⟩

#print axioms cap449_pivot_first_reads
end Matmul4x4.Proofs.PivotFirstReads
