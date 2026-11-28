import Matmul4x4.Proofs.RankLossResult

namespace Matmul4x4.Proofs.ProjectedLifetime

open Matmul4x4.Spec Pigeonhole TierDecomp Algebra SpaceTime LoomisWhitney DependencyPaths CutwidthM1

/-- The charged address supplies a read of its cut version before replacement
(or at exit). Its projected value can be generated without that observation. -/
noncomputable def remainingPorts (project : Poly → Nat → Bool) (m : Mem)
    (post : List Inst) (outs : List Nat) (charged : Nat) :=
  ((liveTau post outs).filter (fun a => a != charged)).map
    (fun a => project ((memGet m a).getD []))

private theorem removed_lt (charged : Nat) {xs : List Nat} (hm : charged ∈ xs) :
    (xs.filter (fun a => a != charged)).length < xs.length := by
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
    by_cases he : x = charged
    · subst x
      have h := (List.filter_sublist (p := fun a => a != charged) (l := xs)).length_le
      simpa using Nat.lt_succ_of_le h
    · have ht : charged ∈ xs := (List.mem_cons.mp hm).resolve_left (Ne.symm he)
      simpa [he] using Nat.succ_lt_succ (ih ht)

private theorem read_before_overwrite (post : List Inst) {charged : Nat}
    (h : charged ∈ readBeforeWrite post) :
    ∃ pre i rest, post = pre ++ i :: rest ∧ charged ∈ instSrcs i ∧
      charged ∉ pre.map instDst := by
  induction post with
  | nil => simp [readBeforeWrite] at h
  | cons i tail ih =>
    simp only [readBeforeWrite, List.mem_append, List.mem_filter] at h
    rcases h with hs | ⟨ht, hn⟩
    · exact ⟨[], i, tail, rfl, hs, by simp⟩
    · obtain ⟨pre, j, rest, he, hs, hm⟩ := ih ht
      have hne : charged ≠ instDst i := of_decide_eq_true hn
      exact ⟨i :: pre, j, rest, by simp [he], hs, by simp [hne, hm]⟩

/-- The charged port is realized by a later instruction source of the same
version, or by an exit read after an overwrite-free suffix. -/
theorem charged_observation (post : List Inst) (outs : List Nat) {charged : Nat}
    (h : charged ∈ liveAt post outs) :
    (∃ pre i rest, post = pre ++ i :: rest ∧ charged ∈ instSrcs i ∧
      charged ∉ pre.map instDst) ∨
    (charged ∈ outs ∧ charged ∉ post.map instDst) := by
  simp only [liveAt, List.mem_append, List.mem_filter] at h
  rcases h with hi | ⟨ho, hn⟩
  · exact Or.inl (read_before_overwrite post hi)
  · exact Or.inr ⟨ho, of_decide_eq_true hn⟩

/-- A physically observed cut version whose projection is redundant consumes
one additional live address even if its own address is cheap. -/
theorem suffix_reads_with_redundant_port (p : Program) (post : List Inst) (S n charged : Nat)
    (project : Poly → Nat → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (seeds : List (Nat → Bool))
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (hout : ∀ a ∈ p.outputs, a ≥ 1)
    (hgate : ∀ pre i rest m₁ m₂ c₁ c₂,
      post = pre ++ i :: rest → runOps m c pre = some (m₁,c₁) →
      stepInst m₁ c₁ i = some (m₂,c₂) → MulPorts project seeds i m₁ m₂)
    (witnesses : List (Nat → Bool)) (hlen : witnesses.length = n)
    (pivot : Nat → Nat)
    (hpiv : ∀ i j, i < n → j < n → nthDef portSpace.zero witnesses i (pivot j) = (i == j))
    (hcert : ∀ gs : List (Nat → Bool),
       (∀ a ∈ p.outputs, ∀ v, memGet f a = some v → InSpan portSpace gs (project v)) →
       (∀ pre i rest m₁ c₁ a v, post = pre ++ i :: rest →
        runOps m c pre = some (m₁,c₁) → a ∈ instSrcs i → memGet m₁ a = some v →
        InSpan portSpace gs (project v)) →
       ∀ w ∈ witnesses, InSpan portSpace gs w)
    (hcharged : charged ∈ liveAt post p.outputs)
    (hdependent : InSpan portSpace (remainingPorts project m post p.outputs charged ++ seeds)
      (project ((memGet m charged).getD []))) :
    n + 1 - (S + seeds.length) ≤ countGt S (allSrcs post) + exitReadsAbove S p := by
  let gs := remainingPorts project m post p.outputs charged ++ seeds
  obtain ⟨hfinal, hreads⟩ := replay_ports project hadd hsub seeds gs
    (fun _ h => List.mem_append_right _ h) post p.outputs hr hgate (by
      intro a ha v hv
      by_cases he : a = charged
      · subst a
        simpa only [hv, Option.getD_some] using hdependent
      · apply inSpan_mem portSpace gs
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨a, List.mem_filter.mpr
          ⟨(mem_dedupNat _).mpr ha, by simp [he]⟩, by simp [hv]⟩)
  have hdim := pivots_le_length portSpace gs witnesses (fun j v => v (pivot j))
    (fun _ => rfl) (fun _ _ _ => rfl) (by simpa only [hlen] using hpiv)
    (hcert gs hfinal hreads)
  have hm : charged ∈ liveTau post p.outputs := (mem_dedupNat _).mpr hcharged
  have hstrict := removed_lt charged hm
  have hcharge := suffix_exit_reads_ge S p post hr hout
  simp only [hlen, gs, remainingPorts, List.length_append, List.length_map] at hdim
  omega

/-- At a last full pure-read cut, a retained carrier or a fresh product
already present at the cut raises the usual 35-port floor by one if its
projection is generated by the other observations and the head seed. -/
theorem critical_cut_with_redundant_port (p : Program) (S charged : Nat)
    (pre : List Inst) (head : Inst) (tail : List Inst)
    {m next f : Mem} {c cn cf : Nat}
    (hops : p.ops = pre ++ head :: tail)
    (hpre : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hhead : stepInst m c head = some (next,cn))
    (htail : runOps next cn tail = some (f,cf))
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hfull : ∀ u, InSpan linXorMod (SuffixTrace.pureReads m (head :: tail)) (unitVec u))
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (hkill : ∀ x ∈ SuffixTrace.pureReads next tail, dual x = false)
    (row col : Fin 4 → Fin 4) (coord : Fin 4 → Fin 32)
    (hpiv : ∀ j t : Fin 4, dual (iota (cOut (row j) (col j)) (coord t)) = (j == t))
    (hcharged : charged ∈ liveAt (head :: tail) p.outputs)
    (hdependent :
      let project := rankLossProjection dual coord
      InSpan portSpace
        (remainingPorts project m (head :: tail) p.outputs charged ++
          [project ((memGet next (instDst head)).getD [])])
        (project ((memGet m charged).getD []))) :
    36 - S ≤ opsReadsAbove S p + exitReadsAbove S p := by
  open RankLossPivots in
  have hr : runOps m c (head :: tail) = some (f,cf) := by simpa [runOps,hhead] using htail
  have hdeg := runOps_preserves_validDeg pre hpre
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  have hg := RankLossGates.single_seed_gate dual coord hz ha head tail hhead hdeg hkill
  obtain h := suffix_reads_with_redundant_port p (head :: tail) S 36 charged
    (rankLossProjection dual coord) (rankLossProjection_add dual coord ha)
    (rankLossProjection_sub dual coord ha) _ hr (collectOutputs_props p.outputs hcol).2.1
    hg witnesses witnesses_len id witnesses_pivot
    (fun gs hfinal hreads => witnesses_span p hcol dual coord row col hpiv _ hfull gs
      (RankLossResult.pure_read_ports dual hz coord hr gs hreads) hfinal)
    hcharged hdependent
  have htotal : opsReadsAbove S p =
      countGt S (allSrcs pre) + countGt S (allSrcs (head :: tail)) := by
    unfold opsReadsAbove
    rw [hops, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs]
  simp only [List.length_cons, List.length_nil] at h
  omega

/-- After one input-coordinate loss, a later product whose projection is
redundant can be charged without a head seed. The 31 remaining input units
and four output contractions already require 35 other live addresses. -/
theorem one_coordinate_window_with_redundant_port
    (p : Program) (post : List Inst) (S charged : Nat)
    {m f : Mem} {c cf : Nat}
    (hr : runOps m c post = some (f,cf))
    (hdeg : ∀ a v, memGet m a = some v → ValidDeg v)
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (missing : Fin 32)
    (hunit : ∀ i : Fin 32, i ≠ missing →
      InSpan linXorMod (SuffixTrace.pureReads m post) (unitVec i))
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (hkill : ∀ x ∈ SuffixTrace.pureReads m post, dual x = false)
    (row col : Fin 4 → Fin 4) (coord : Fin 4 → Fin 32)
    (hpiv : ∀ j t : Fin 4, dual (iota (cOut (row j) (col j)) (coord t)) = (j == t))
    (hcharged : charged ∈ liveAt post p.outputs)
    (hdependent :
      let project := rankLossProjection dual coord
      InSpan portSpace (remainingPorts project m post p.outputs charged)
        (project ((memGet m charged).getD []))) :
    36 - S ≤ countGt S (allSrcs post) + exitReadsAbove S p := by
  open RankLossPivots in
  let pivot (j : Nat) := if j < missing.val then j else j + 1
  let w (j : Fin 35) := nthDef portSpace.zero witnesses (pivot j)
  have hlt (j : Nat) (hj : j < 35) : pivot j < 36 := by
    dsimp [pivot]
    split <;> omega
  have hinj (i j : Nat) : (pivot i == pivot j) = (i == j) := by
    by_cases he : i = j
    · subst j
      simp only [beq_self_eq_true]
    · have hn : pivot i ≠ pivot j := by
        dsimp [pivot]
        split <;> split <;> omega
      rw [beq_false_of_ne' hn, beq_false_of_ne' he]
  have hgate : ∀ pre i rest m₁ m₂ c₁ c₂,
      post = pre ++ i :: rest → runOps m c pre = some (m₁,c₁) →
      stepInst m₁ c₁ i = some (m₂,c₂) →
      MulPorts (rankLossProjection dual coord) [] i m₁ m₂ := by
    intro pre i rest m₁ m₂ c₁ c₂ he hp hs hm v hv
    cases i with
    | mul d s t =>
      have zero := RankLossGates.product_projects_zero dual coord hz ha
        (runOps_preserves_validDeg pre hp hdeg) hs
        (fun a x hsrc hx hq => hkill _ (he ▸ SuffixTrace.read_mem pre rest hp hs hsrc hx hq)) hv
      rw [zero]
      exact inSpan_zero portSpace _
    | add | sub | copy => contradiction
  have bound := suffix_reads_with_redundant_port p post S 35 charged
    (rankLossProjection dual coord) (rankLossProjection_add dual coord ha)
    (rankLossProjection_sub dual coord ha) [] hr (collectOutputs_props p.outputs hcol).2.1
    hgate ((finList 35).map w) (by simp [length_finList]) pivot (by
      intro i j hi hj
      rw [nthDef_finList_map portSpace.zero w ⟨i,hi⟩]
      exact (witnesses_pivot _ _ (hlt i hi) (hlt j hj)).trans (hinj i j)) (by
      intro gs hfinal hreads v hv
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
      apply witness_at_span p hcol dual coord row col hpiv _ ⟨pivot i,hlt i i.isLt⟩
      · intro hi
        apply hunit
        intro he
        have he' := congrArg Fin.val he
        change pivot i.val = missing.val at he'
        dsimp [pivot] at he'
        split at he' <;> omega
      · exact RankLossResult.pure_read_ports dual hz coord hr gs hreads
      · exact hfinal)
    hcharged (by simpa using hdependent)
  simpa using bound

end Matmul4x4.Proofs.ProjectedLifetime
