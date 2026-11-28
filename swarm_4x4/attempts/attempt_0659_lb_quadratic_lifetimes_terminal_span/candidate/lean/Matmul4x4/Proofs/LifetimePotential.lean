import Matmul4x4.Proofs.RankLossResult

namespace Matmul4x4.Proofs.LifetimePotential

open Matmul4x4.Spec Pigeonhole SpaceTime TierDecomp CutwidthM1 DependencyPaths FourUse Classical

noncomputable def high (S : Nat) (xs : List Nat) : List Nat :=
  xs.filter (fun a => decide (S < a))

private theorem mem_high {S a : Nat} {xs : List Nat} :
    a ∈ high S xs ↔ a ∈ xs ∧ S < a := by
  simp [high]

private theorem high_length (S : Nat) (xs : List Nat) :
    (high S xs).length = countGt S xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (List.filter _ (a :: xs)).length = b2n (decide (S < a)) + countGt S xs
    by_cases h : S < a <;>
      simp [h, b2n, show (List.filter (fun x : Nat => decide (S < x)) xs).length =
        countGt S xs from ih, Nat.add_comm]

noncomputable def inventory (S : Nat) (ops : List Inst) (outs : List Nat) : List Nat :=
  high S (liveTau ops outs)

/-- A read before this write sees the old version, even when it uses the destination address. -/
noncomputable def persistent (S : Nat) (i : Inst) (rest : List Inst) (outs : List Nat) :
    List Nat :=
  (inventory S rest outs).filter (fun a => decide (a ≠ instDst i))

noncomputable def fresh (S : Nat) (i : Inst) (rest : List Inst) (outs : List Nat) : List Nat :=
  dedupNat ((high S (instSrcs i)).filter (fun a => decide (a ∉ persistent S i rest outs)))

noncomputable def born (S : Nat) (i : Inst) (rest : List Inst) (outs : List Nat) : Nat :=
  if instDst i ∈ inventory S rest outs then 1 else 0

private theorem mem_live_cons {a : Nat} {i : Inst} {rest : List Inst} {outs : List Nat} :
    a ∈ liveTau (i :: rest) outs ↔
      a ∈ instSrcs i ∨ (a ∈ liveTau rest outs ∧ a ≠ instDst i) := by
  simp only [liveTau, mem_dedupNat]
  constructor
  · intro h
    simp only [liveAt, readBeforeWrite, List.mem_append, List.mem_filter,
      List.map_cons, List.mem_cons, decide_eq_true_eq, not_or] at h
    rcases h with (h | ⟨h, ne⟩) | ⟨h, ne, nt⟩
    · exact Or.inl h
    · exact Or.inr ⟨List.mem_append_left _ h, ne⟩
    · exact Or.inr ⟨List.mem_append_right _ (List.mem_filter.mpr ⟨h, decide_eq_true nt⟩), ne⟩
  · rintro (h | ⟨h, ne⟩)
    · exact mem_liveAt_of_src rest outs h
    · exact mem_liveAt_of_ne_dst rest outs h ne

private theorem noDup_join {xs ys : List Nat} (nx : NoDup xs) (ny : NoDup ys)
    (disj : ∀ a ∈ xs, a ∉ ys) : NoDup (xs ++ ys) := by
  induction xs with
  | nil => exact ny
  | cons x xs ih =>
    obtain ⟨hx, nxt⟩ := nx
    exact ⟨fun h => (List.mem_append.mp h).elim hx (disj x (by simp)),
      ih nxt (fun a ha => disj a (by simp [ha]))⟩

private theorem inventory_split (S : Nat) (i : Inst) (rest : List Inst) (outs : List Nat) :
    (inventory S (i :: rest) outs).length =
      (persistent S i rest outs).length + (fresh S i rest outs).length := by
  let keep := persistent S i rest outs
  let enter := fresh S i rest outs
  have nk : NoDup keep := noDup_filter _ (noDup_filter _ (noDup_dedupNat _))
  have ne : NoDup enter := noDup_dedupNat _
  have disj : ∀ a ∈ keep, ∀ b ∈ enter, a ≠ b := by
    intro a ha b hb eq
    subst b
    have hh := List.mem_filter.mp ((mem_dedupNat _).mp hb)
    exact (of_decide_eq_true hh.2) ha
  have nd : NoDup (keep ++ enter) := noDup_join nk ne (fun a ha hb => disj a ha a hb rfl)
  have sets (a : Nat) : a ∈ inventory S (i :: rest) outs ↔ a ∈ keep ++ enter := by
    simp only [inventory, mem_high, mem_live_cons, keep, enter, persistent, fresh,
      mem_dedupNat, List.mem_filter, List.mem_append, decide_eq_true_eq]
    constructor
    · rintro ⟨h, high⟩
      by_cases keep : (a ∈ liveTau rest outs ∧ S < a) ∧ a ≠ instDst i
      · exact Or.inl keep
      · exact Or.inr ⟨⟨h.resolve_right (fun q => keep ⟨⟨q.1,high⟩,q.2⟩), high⟩,keep⟩
    · rintro (⟨⟨h,high⟩,ne⟩ | ⟨⟨h,high⟩,_⟩)
      · exact ⟨Or.inr ⟨h,ne⟩,high⟩
      · exact ⟨Or.inl h,high⟩
  have h1 := noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _)) (fun a h => (sets a).mp h)
  have h2 := noDup_sublist_le 0 nd (fun a h => (sets a).mpr h)
  have eq : (inventory S (i :: rest) outs).length = (keep ++ enter).length := Nat.le_antisymm h1 h2
  simpa only [List.length_append] using eq

private theorem inventory_delete (S : Nat) (i : Inst) (rest : List Inst) (outs : List Nat) :
    (inventory S rest outs).length =
      (persistent S i rest outs).length + born S i rest outs := by
  let dst := instDst i
  have step (xs : List Nat) (nd : NoDup xs) :
      xs.length = (xs.filter (fun a => decide (a ≠ dst))).length +
        (if dst ∈ xs then 1 else 0) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      obtain ⟨na,nx⟩ := nd
      by_cases h : a = dst
      · subst a
        simpa [na] using ih nx
      · have ne : dst ≠ a := Ne.symm h
        simp [h, ne, ih nx, Nat.add_right_comm]
  exact step _ (noDup_filter _ (noDup_dedupNat _))

private theorem fresh_le (S : Nat) (i : Inst) (rest : List Inst) (outs : List Nat) :
    (fresh S i rest outs).length ≤ countGt S (instSrcs i) := by
  rw [← high_length]
  exact noDup_sublist_le 0 (noDup_dedupNat _) (fun a h =>
    (List.mem_filter.mp ((mem_dedupNat _).mp h)).1)

/-- Includes a reread of a surviving version and a second operand occurrence of one address. -/
noncomputable def repeated (S : Nat) (i : Inst) (rest : List Inst) (outs : List Nat) : Nat :=
  countGt S (instSrcs i) - (fresh S i rest outs).length

noncomputable def birthCount (S : Nat) (select : Inst → Bool) (outs : List Nat) :
    List Inst → Nat
  | [] => 0
  | i :: rest =>
    (if select i then born S i rest outs else 0) + birthCount S select outs rest

noncomputable def repeatCount (S : Nat) (outs : List Nat) : List Inst → Nat
  | [] => 0
  | i :: rest => repeated S i rest outs + repeatCount S outs rest

/-- Exact distinct-version accounting. High product writes, high nonproduct writes,
    and repeated reads consume separate units of the same budget. -/
theorem version_budget (S : Nat) (ops : List Inst) (outs : List Nat)
    (hout : NoDup outs) :
    (inventory S ops outs).length + birthCount S isMulInst outs ops +
      birthCount S (fun i => !isMulInst i) outs ops + repeatCount S outs ops =
      countGt S (allSrcs ops) + countGt S outs := by
  induction ops with
  | nil =>
    rw [inventory, high_length]
    have eq : ∀ xs : List Nat, NoDup xs → dedupNat xs = xs := by
      intro xs hn
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        obtain ⟨ha,ht⟩ := hn
        simp [dedupNat, ha, ih ht]
    have hnil : liveTau [] outs = dedupNat outs := by
      simp [liveTau, liveAt, readBeforeWrite, List.filter_eq_self.mpr (fun x _ => rfl)]
    simp [hnil, eq outs hout, birthCount, repeatCount, allSrcs, countGt]
  | cons i rest ih =>
    have h1 := inventory_split S i rest outs
    have h2 := inventory_delete S i rest outs
    have h3 := fresh_le S i rest outs
    simp only [birthCount, repeatCount, repeated, allSrcs, countGt_append]
    rcases Bool.eq_false_or_eq_true (isMulInst i) with hi | hi <;> simp only [hi, Bool.not_false, Bool.not_true, ite_true,
      Bool.false_eq_true, ite_false] <;> omega

section Rank

variable {V : Type} (space : XorMod V)

/-- The generators may lie outside the list being covered. -/
def Covers (xs gs : List V) : Prop :=
  ∀ x ∈ xs, InSpan space gs x

private theorem exists_least (P : Nat → Prop) {n : Nat} (h : P n) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ j, j < n ∧ P j
    · obtain ⟨j,hj,hP⟩ := smaller
      exact ih j hj hP
    · exact ⟨n,h,fun j hj => by
        apply Classical.byContradiction
        intro hlt
        exact smaller ⟨j,by omega,hj⟩⟩

private theorem exists_relativeRank (context xs : List V) :
    ∃ k, (∃ gs, gs.length = k ∧ Covers space xs (context ++ gs)) ∧
      ∀ gs, Covers space xs (context ++ gs) → k ≤ gs.length := by
  have h := exists_least (fun k => ∃ gs, gs.length = k ∧ Covers space xs (context ++ gs))
    (n := xs.length) ⟨xs,rfl,fun x hx => inSpan_mem space _ (List.mem_append_right _ hx)⟩
  obtain ⟨k,hk,hle⟩ := h
  exact ⟨k,hk,fun gs hg => hle gs.length ⟨gs,rfl,hg⟩⟩

/-- Minimum number of additional generators beyond a given span. -/
noncomputable def relativeRank (context xs : List V) : Nat :=
  choose (exists_relativeRank space context xs)

theorem relativeRank_spec (context xs : List V) :
    (∃ gs, gs.length = relativeRank space context xs ∧ Covers space xs (context ++ gs)) ∧
      ∀ gs, Covers space xs (context ++ gs) → relativeRank space context xs ≤ gs.length :=
  choose_spec (exists_relativeRank space context xs)

noncomputable def spanRank (xs : List V) : Nat := relativeRank space [] xs

theorem spanRank_spec (xs : List V) :
    (∃ gs, gs.length = spanRank space xs ∧ Covers space xs gs) ∧
      ∀ gs, Covers space xs gs → spanRank space xs ≤ gs.length := by
  simpa only [spanRank,List.nil_append] using relativeRank_spec space [] xs

theorem spanRank_le_length (xs : List V) : spanRank space xs ≤ xs.length :=
  (spanRank_spec space xs).2 xs (fun _ hx => inSpan_mem space xs hx)

private theorem spanRank_mono {xs ys : List V} (h : ∀ x ∈ xs, x ∈ ys) :
    spanRank space xs ≤ spanRank space ys := by
  obtain ⟨gs,hlen,cover⟩ := (spanRank_spec space ys).1
  rw [← hlen]
  exact (spanRank_spec space xs).2 gs (fun x hx => cover x (h x hx))

private theorem spanRank_join (xs ys : List V) :
    spanRank space (xs ++ ys) ≤ spanRank space xs + ys.length := by
  obtain ⟨gs,hlen,cover⟩ := (spanRank_spec space xs).1
  rw [← hlen, ← List.length_append]
  apply (spanRank_spec space (xs ++ ys)).2
  intro x hx
  rcases List.mem_append.mp hx with hx | hy
  · exact inSpan_mono space gs (fun v hv => inSpan_mem space _ (List.mem_append_left _ hv))
      (cover x hx)
  · exact inSpan_mem space _ (List.mem_append_right _ hy)

/-- Universal surviving rank inequalities on a read-before-write replacement.
    Independent births refund rank, while dependent births refund nullity. -/
theorem replacement_rank (kept freshValues birthValues : List V)
    {readCount : Nat} (hc : freshValues.length ≤ readCount) :
    (spanRank space (kept ++ freshValues) +
      (spanRank space (kept ++ birthValues) - spanRank space kept) ≤
      spanRank space (kept ++ birthValues) + readCount) ∧
    (((kept ++ freshValues).length - spanRank space (kept ++ freshValues)) +
      (birthValues.length - (spanRank space (kept ++ birthValues) - spanRank space kept)) ≤
      ((kept ++ birthValues).length - spanRank space (kept ++ birthValues)) + readCount) := by
  have beforeLow := spanRank_mono space (xs := kept) (ys := kept ++ freshValues)
    (fun x hx => List.mem_append_left _ hx)
  have afterLow := spanRank_mono space (xs := kept) (ys := kept ++ birthValues)
    (fun x hx => List.mem_append_left _ hx)
  have beforeHigh := spanRank_join space kept freshValues
  have afterHigh := spanRank_join space kept birthValues
  have keepCap := spanRank_le_length space kept
  simp only [List.length_append]
  omega

end Rank

private noncomputable def cutForms (project : Poly → Nat → Bool) (m : Mem)
    (addresses : List Nat) : List (Nat → Bool) :=
  addresses.map (fun a => project ((memGet m a).getD []))

private noncomputable def cheapLive (S : Nat) (post : List Inst) (outs : List Nat) : List Nat :=
  (liveTau post outs).filter (fun a => decide (a ≤ S))

/-- Counts high cut versions that are redundant modulo cheap cut values and product seeds. -/
noncomputable def boundaryNullity (S : Nat) (post : List Inst) (outs : List Nat) (m : Mem)
    (project : Poly → Nat → Bool) (seeds : List (Nat → Bool)) : Nat :=
  let highs := cutForms project m (inventory S post outs)
  highs.length - relativeRank portSpace (cutForms project m (cheapLive S post outs) ++ seeds) highs

/-- Every required projected pivot uses the same cut basis and formation seeds.
    Redundant high cut projections leave an explicit slack in the read budget. -/
theorem rank_and_birth_budget (p : Program) (post : List Inst) (S n : Nat)
    (project : Poly → Nat → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (seeds : List (Nat → Bool))
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (hout : NoDup p.outputs) (positive : ∀ a ∈ p.outputs, a ≥ 1)
    (hgate : ∀ pre i rest m₁ m₂ c₁ c₂,
      post = pre ++ i :: rest → runOps m c pre = some (m₁,c₁) →
      stepInst m₁ c₁ i = some (m₂,c₂) → MulPorts project seeds i m₁ m₂)
    (witnesses : List (Nat → Bool)) (hlen : witnesses.length = n)
    (hpiv : ∀ i j, i < n → j < n → nthDef portSpace.zero witnesses i j = (i == j))
    (hcert : ∀ gs : List (Nat → Bool),
       (∀ a ∈ p.outputs, ∀ v, memGet f a = some v → InSpan portSpace gs (project v)) →
       (∀ pre i rest m₁ c₁ a v, post = pre ++ i :: rest →
        runOps m c pre = some (m₁,c₁) → a ∈ instSrcs i → memGet m₁ a = some v →
        InSpan portSpace gs (project v)) →
       ∀ w ∈ witnesses, InSpan portSpace gs w) :
    n + birthCount S isMulInst p.outputs post + birthCount S (fun i => !isMulInst i) p.outputs post +
      repeatCount S p.outputs post + boundaryNullity S post p.outputs m project seeds ≤
      S + seeds.length + countGt S (allSrcs post) + exitReadsAbove S p := by
  let highs := cutForms project m (inventory S post p.outputs)
  let lows := cutForms project m (cheapLive S post p.outputs)
  let context := lows ++ seeds
  obtain ⟨basis,hbasis,cover⟩ := (relativeRank_spec portSpace context highs).1
  let gs := context ++ basis
  obtain ⟨hfinal,hreads⟩ := replay_ports project hadd hsub seeds gs
    (fun _ h => List.mem_append_left _ (List.mem_append_right _ h)) post p.outputs hr hgate (by
      intro a ha v hv
      have ht := (mem_dedupNat _).mpr ha
      by_cases hi : S < a
      · have member : project v ∈ highs :=
          List.mem_map.mpr ⟨a, mem_high.mpr ⟨ht,hi⟩, by simp [hv]⟩
        exact cover _ member
      · apply inSpan_mem portSpace gs
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
          ⟨a,List.mem_filter.mpr ⟨ht,decide_eq_true (by omega)⟩,by simp [hv]⟩)))
  have hdim := pivots_le_length portSpace gs witnesses (fun j v => v j)
    (fun _ => rfl) (fun _ _ _ => rfl) (by simpa only [hlen] using hpiv)
    (hcert gs hfinal hreads)
  have hlt := countGt_ge_sub S (liveTau post p.outputs) (by
    intro a ha
    rcases List.mem_append.mp (liveAt_sub_allSrcs_append_outs post p.outputs
      ((mem_dedupNat _).mp ha)) with hin | hout
    · exact allSrcs_pos_of_runOps post hr a hin
    · exact positive a hout) (noDup_dedupNat _)
  have hsplit := length_eq_filter_le_add_countGt S (liveTau post p.outputs)
  have lowCap : lows.length ≤ S := by
    simp only [lows,cutForms,cheapLive,List.length_map]
    omega
  have rankCap := (relativeRank_spec portSpace context highs).2 highs
    (fun x hx => inSpan_mem portSpace _ (List.mem_append_right _ hx))
  have budget := version_budget S post p.outputs hout
  have hrank : n ≤ lows.length + seeds.length + relativeRank portSpace context highs := by
    simpa only [hlen, gs, context, List.length_append, hbasis] using hdim
  change n + _ + _ + _ + (highs.length - relativeRank portSpace context highs) ≤ _
  have eq : highs.length = (inventory S post p.outputs).length := List.length_map _
  unfold exitReadsAbove
  omega

/-- At the last full pure-read boundary, the same budget pays for the live projected
    rank, later high writes, repeated high reads, and final output reads. -/
theorem rank_loss_lifetime (p : Program) (hv : ValidMatmul4x4 p) (S : Nat) :
    ∃ pre i tail m c next c', ∃ (project : Poly → Nat → Bool) (seeds : List (Nat → Bool)),
      p.ops = pre ++ i :: tail ∧ runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c i = some (next,c') ∧
      (∀ u, InSpan Algebra.linXorMod (SuffixTrace.pureReads m (i :: tail)) (Algebra.unitVec u)) ∧
      (∃ u, ¬ InSpan Algebra.linXorMod (SuffixTrace.pureReads next tail) (Algebra.unitVec u)) ∧
      36 + countGt S (allSrcs pre) + birthCount S isMulInst p.outputs (i :: tail) +
        birthCount S (fun j => !isMulInst j) p.outputs (i :: tail) +
        repeatCount S p.outputs (i :: tail) + boundaryNullity S (i :: tail) p.outputs m project seeds ≤
      S + (if isMulInst i then 1 else 0) + opsReadsAbove S p + exitReadsAbove S p := by
  obtain ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,full,missing,project,seeds,seedCap,ha,hb,hg,hcert⟩ :=
    RankLossResult.rank_loss_port_certificate p hv
  refine ⟨pre,i,tail,m,c,next,c',project,seeds,hp,hr,hs,full,missing,?_⟩
  have hpost : runOps m c (i :: tail) = some (f,cf) := by simpa only [runOps,hs] using ht
  obtain ⟨_,_,_,_,_,_,col⟩ := unpack_valid p hv
  obtain ⟨_,_,nd⟩ := Algebra.noDup_outputs_of_valid col
  have pos := (collectOutputs_props p.outputs col).2.1
  have budget := rank_and_birth_budget p (i :: tail) S 36 project ha hb seeds hpost nd pos hg
    RankLossPivots.witnesses RankLossPivots.witnesses_len RankLossPivots.witnesses_pivot hcert
  have split : opsReadsAbove S p =
      countGt S (allSrcs pre) + countGt S (allSrcs (i :: tail)) := by
    simp only [opsReadsAbove,hp,sumList_append,sumList_ops_eq_countGt_allSrcs]
  omega

end Matmul4x4.Proofs.LifetimePotential
