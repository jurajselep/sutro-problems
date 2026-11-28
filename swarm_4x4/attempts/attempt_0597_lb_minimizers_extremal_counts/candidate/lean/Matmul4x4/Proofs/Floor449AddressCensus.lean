import Matmul4x4.Proofs.Floor449Census

namespace Matmul4x4.Proofs.Floor449AddressCensus
open Classical Matmul4x4.Spec Pigeonhole TierDecomp SpaceTime FourUse Algebra CutwidthM1

private theorem hits_le_count (a : Nat) (mem : Mem) (xs : List Nat) :
    addrQZHits a mem xs ≤ xs.count a := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.count_cons]
    change (match memGet mem x with
      | some v => b2n (decide (x=a ∧ isQZero v))
      | none => 0) + addrQZHits a mem xs ≤ _
    by_cases eq : x = a
    · subst x
      simp only [beq_self_eq_true, ite_true]
      have head : (match memGet mem a with
          | some v => b2n (decide (a=a ∧ isQZero v))
          | none => 0) ≤ 1 := by
        cases memGet mem a with
        | none => exact Nat.zero_le _
        | some v => exact b2n_le_one _
      have := Nat.add_le_add head ih
      simpa only [Nat.add_comm] using this
    · have neq : (x == a) = false := beq_eq_false_iff_ne.mpr eq
      simp only [neq, Bool.false_eq_true, ite_false, Nat.add_zero]
      have head : (match memGet mem x with
          | some v => b2n (decide (x=a ∧ isQZero v))
          | none => 0) = 0 := by
        cases memGet mem x <;> simp [eq,b2n]
      rw [head, Nat.zero_add]
      exact ih

private theorem mul_hits_le_count (a : Nat) (ops : List Inst) (mem : Mem) :
    traceMulQZHits a mem ops ≤ (allSrcs ops).count a := by
  induction ops generalizing mem with
  | nil => exact Nat.zero_le _
  | cons i ops ih =>
    simp only [allSrcs, List.count_append, traceMulQZHits]
    have head := hits_le_count a mem (instSrcs i)
    cases hs : stepInst mem 0 i with
    | none => cases h : isMulInst i <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega
    | some pair =>
      obtain ⟨next,k⟩ := pair
      have tail := ih next
      cases h : isMulInst i <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega

private theorem indicator_sum (a : Nat) (xs : List Nat) (nd : NoDup xs) :
    sumList (fun x => if a == x then 1 else 0) xs = if a ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := ih nd.2
    simp only [sumList_cons,List.mem_cons]
    by_cases eq : a = x
    · subst x
      rw [ht]
      simp [nd.1]
    · rw [ht]
      simp [eq]

private theorem count_sum (xs ks : List Nat) (nd : NoDup ks) (cover : ∀ a∈xs, a∈ks) :
    sumList (fun a => xs.count a) ks = xs.length := by
  induction xs with
  | nil => simp [sumList_const]
  | cons x xs ih =>
    simp only [List.count_cons,List.length_cons,sumList_add]
    rw [indicator_sum x ks nd, ite_eq_left (cover x (by simp))]
    rw [ih (fun a ha => cover a (List.mem_cons_of_mem x ha))]

private theorem filter_weight (xs : List Nat) (p : Nat → Bool) :
    sumList (fun a => if p a then 3 else 0) xs = 3*(xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [h,sumList_cons,ih] <;> omega

/-- Every input address whose pure nonmultiplication count is zero consumes at least
three duplicate read occurrences in its address tier. -/
theorem duplicate_budget (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost≤449)
    (S : Nat) :
    let m := p.inputs.zip (symbolicInputs 4)
    3*(32-S) + (35-S) ≤
      3*traceNonMulQZero S m p.ops + (opsReadsAbove S p + exitReadsAbove S p) := by
  obtain ⟨ilen,ipos,ind,_,_,run,col⟩ := unpack_valid p hv
  let m := p.inputs.zip (symbolicInputs 4)
  let stream := Floor449Tiers.reads p
  let xs := stream.filter (fun a => decide (S<a))
  let ks := dedupNat xs
  let ins := p.inputs.filter (fun a => decide (S<a))
  let missing := fun a => decide (a∈ins ∧ traceNonMulQZHits a m p.ops=0)
  let absent := ks.filter missing
  have ksnd : NoDup ks := noDup_dedupNat _
  have insnd : NoDup ins := noDup_filter _ ind
  have ins_hi (a : Nat) (ha : a∈ins) : S<a :=
    of_decide_eq_true (List.mem_filter.mp ha).2
  have ins_in (a : Nat) (ha : a∈ins) : a∈p.inputs := (List.mem_filter.mp ha).1
  have amp (a : Nat) (ha : a∈ins) :
      4≤4*traceNonMulQZHits a m p.ops+traceMulQZHits a m p.ops := by
    obtain ⟨i,hi,rfl⟩ := exists_nthDef_of_mem 0 p.inputs (ins_in a ha)
    rw [ilen] at hi
    exact input_4read_amplification p ilen run col ⟨i,hi⟩
  have hit (a : Nat) (ha : a∈ins) :
      traceMulQZHits a m p.ops ≤ xs.count a := by
    have mcount := mul_hits_le_count a p.ops m
    have high : decide (S<a) = true := decide_eq_true (ins_hi a ha)
    change _ ≤ (stream.filter (fun b => decide (S<b))).count a
    rw [List.count_filter (p:=fun b : Nat => decide (S<b)) high]
    change _ ≤ (allSrcs p.ops ++ p.outputs).count a
    rw [List.count_append]
    omega
  have in_xs (a : Nat) (ha : a∈ins) : a∈xs := by
    have source : a∈allSrcs p.ops := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨z1,z2⟩ := traceQZHits_eq_zero_of_not_allSrcs p.ops hn m
      have h := amp a ha
      omega
    exact List.mem_filter.mpr ⟨List.mem_append_left _ source,decide_eq_true (ins_hi a ha)⟩
  have ks_cover (a : Nat) (ha : a∈xs) : a∈ks := (mem_dedupNat _).mpr ha
  have lower (a : Nat) (ha : a∈ks) :
      1+(if missing a then 3 else 0) ≤ xs.count a := by
    have hx := (mem_dedupNat _).mp ha
    by_cases hm : a∈ins ∧ traceNonMulQZHits a m p.ops=0
    · have h := amp a hm.1
      have bound := hit a hm.1
      simp only [missing,decide_eq_true hm,ite_true]
      omega
    · simp only [missing,decide_eq_false hm,Bool.false_eq_true,ite_false,Nat.add_zero]
      exact List.count_pos_iff.mpr hx
  have spent := sumList_le _ _ ks lower
  rw [count_sum xs ks ksnd ks_cover, sumList_add, sumList_const, filter_weight] at spent
  have budget : ks.length + 3*absent.length ≤ xs.length := by simpa [absent] using spent

  have part (a : Nat) (ha : a∈ins) :
      1 ≤ (if missing a then 1 else 0) + traceNonMulQZHits a m p.ops := by
    by_cases h : traceNonMulQZHits a m p.ops=0
    · simp [missing, ha, h]
    · simp [missing,ha,h]; omega
  have missing_count (ls : List Nat) :
      sumList (fun a => if missing a then 1 else 0) ls = (ls.filter missing).length := by
    induction ls with
    | nil => rfl
    | cons a ls ih => cases hm : missing a <;> simp [hm, sumList_cons, ih] <;> omega
  have ins_part := sumList_le _ _ ins part
  rw [sumList_add,sumList_const,missing_count] at ins_part
  have sub := noDup_sublist_le 0 (noDup_filter missing insnd) (ys:=absent) (fun a ha => by
    obtain ⟨inIns,b⟩ := List.mem_filter.mp ha
    exact List.mem_filter.mpr ⟨ks_cover a (in_xs a inIns),b⟩)
  have non := sumList_nonMulHits_le S p.ops insnd ins_hi m
  have ins_count : 32-S ≤ ins.length := by
    have h := countGt_ge_sub S p.inputs ipos ind
    rw [ilen] at h
    simpa [ins, filter_gt_len_eq_countGt] using h

  let all := dedupNat stream
  have allPos (a : Nat) (ha : a∈all) : 1≤a := by
    have hs : a∈stream := (mem_dedupNat _).mp ha
    obtain h|h := List.mem_append.mp hs
    · exact allSrcs_pos_of_runOps p.ops run a h
    · exact (collectOutputs_props p.outputs col).2.1 a h
  have distinct := countGt_ge_sub S all allPos (noDup_dedupNat _)
  change all.length-S ≤ countGt S all at distinct
  have allSize : all.length=35 := (Floor449Tiers.global_addresses p hv cap).1
  have same := noDup_sublist_le 0 (noDup_filter (fun a => decide (S<a)) (noDup_dedupNat stream))
    (ys:=ks) (fun a ha => by
      obtain ⟨mem,high⟩ := List.mem_filter.mp ha
      exact ks_cover a (List.mem_filter.mpr ⟨(mem_dedupNat _).mp mem,high⟩))
  rw [filter_gt_len_eq_countGt] at same
  have r : xs.length = opsReadsAbove S p + exitReadsAbove S p := by
    simp [xs,stream,Floor449Tiers.reads,filter_gt_len_eq_countGt,
      ←sumList_ops_eq_countGt_allSrcs,opsReadsAbove,exitReadsAbove]
  change countGt S all ≤ ks.length at same
  change 3*(32-S) + (35-S) ≤ 3*traceNonMulQZero S m p.ops +
    (opsReadsAbove S p + exitReadsAbove S p)
  omega

theorem deep_nonmul (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost≤449) :
    let m := p.inputs.zip (symbolicInputs 4)
    16 ≤ traceNonMulQZero 16 m p.ops ∧ 7 ≤ traceNonMulQZero 25 m p.ops := by
  have d16 := duplicate_budget p hv cap 16
  have d25 := duplicate_budget p hv cap 25
  obtain ⟨_,_,_,r16,r25,_,_⟩ := Floor449Tiers.at_floor p hv cap
  dsimp only at d16 d25 ⊢
  constructor <;> omega

theorem amplified_tier (S : Nat) (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hpos_in : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    4 * (32-S) ≤ 4 * traceNonMulQZero S (List.zip p.inputs (symbolicInputs 4)) p.ops +
          traceMulQZero S (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  change 4 * (32-S) ≤ 4 * traceNonMulQZero S initMem p.ops + traceMulQZero S initMem p.ops
  let highInputs := p.inputs.filter (fun a => decide (a > S))
  have hndHigh : NoDup highInputs := noDup_filter _ hnd_in
  have hgt : ∀ a ∈ highInputs, a > S := fun a ha => of_decide_eq_true (mem_filter_imp _ ha).2
  have hlenHigh : highInputs.length ≥ 32-S := by
    have heq := filter_gt_len_eq_countGt S p.inputs
    have hge := countGt_ge_sub S p.inputs hpos_in hnd_in
    dsimp [highInputs]; omega
  have hper_addr : ∀ a ∈ highInputs,
      4 ≤ 4 * traceNonMulQZHits a initMem p.ops + traceMulQZHits a initMem p.ops := by
    intro a ha
    have hain : a ∈ p.inputs := (mem_filter_imp _ ha).1
    obtain ⟨idx, hidx, rfl⟩ := exists_nthDef_of_mem 0 p.inputs hain
    rw [hlen_in] at hidx
    exact input_4read_amplification p hlen_in hrun hcol ⟨idx, hidx⟩
  have hsum_ge : sumList (fun _ => 4) highInputs ≤
      sumList (fun a => 4 * traceNonMulQZHits a initMem p.ops + traceMulQZHits a initMem p.ops) highInputs :=
    sumList_le _ _ highInputs hper_addr
  rw [sumList_const 4 highInputs, sumList_add] at hsum_ge
  have h4mul : ∀ xs : List Nat,
      sumList (fun a => 4 * traceNonMulQZHits a initMem p.ops) xs =
      4 * sumList (fun a => traceNonMulQZHits a initMem p.ops) xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ tl ih => simp only [sumList_cons, ih]; omega
  rw [h4mul] at hsum_ge
  have hub_nm := sumList_nonMulHits_le S p.ops hndHigh hgt initMem
  have hub_m := sumList_mulHits_le S p.ops hndHigh hgt initMem
  omega

def Band (p : Program) (S : Nat) : Prop :=
  let m := p.inputs.zip (symbolicInputs 4)
  traceNonMulQZero S m p.ops + traceMulQZero S m p.ops +
    traceCount isQNonZero S m p.ops + exitReadsAbove S p =
      opsReadsAbove S p + exitReadsAbove S p

theorem band (p : Program) (hv : ValidMatmul4x4 p) (S : Nat) : Band p S := by
  obtain ⟨_,_,_,_,_,run,_⟩ := unpack_valid p hv
  have split := opsReadsAbove_eq_two_split S p.ops run
  have pureSplit := traceQZero_eq_nonMul_add_mul S p.ops (p.inputs.zip (symbolicInputs 4))
  unfold Band opsReadsAbove
  omega

/-- Above 16 at most four reads remain after the mandatory pure nonmultiplication
traffic. Above 25 at most three remain, including output reads. -/
theorem deep_remaining (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost≤449) :
    let m := p.inputs.zip (symbolicInputs 4)
    traceMulQZero 16 m p.ops + traceCount isQNonZero 16 m p.ops + exitReadsAbove 16 p ≤ 4 ∧
    traceMulQZero 25 m p.ops + traceCount isQNonZero 25 m p.ops + exitReadsAbove 25 p ≤ 3 := by
  obtain ⟨_,_,_,r16,r25,_,_⟩ := Floor449Tiers.at_floor p hv cap
  obtain ⟨n16,n25⟩ := deep_nonmul p hv cap
  have b16 := band p hv 16
  have b25 := band p hv 25
  unfold Band at b16 b25
  dsimp only at n16 n25 b16 b25 ⊢
  constructor <;> omega

#print axioms amplified_tier
#print axioms deep_remaining
#print axioms duplicate_budget
#print axioms deep_nonmul
end Matmul4x4.Proofs.Floor449AddressCensus
