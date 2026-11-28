import Matmul4x4.Proofs.RankLossResult

namespace Matmul4x4.Proofs.PairedReadChannels

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.DependencyPaths
open Matmul4x4.Proofs.SuffixTrace Matmul4x4.Proofs.CutwidthM1

abbrev Port := Nat → Bool

noncomputable def paired (S : Nat) (m : Mem) (i : Inst) : Nat := by
  classical
  exact match i with
  | .add _ a b | .sub _ a b =>
      if S < a ∧ S < b ∧ stepPure m i = [] then 1 else 0
  | _ => 0

noncomputable def pairedCount (S : Nat) (m : Mem) : List Inst → Nat
  | [] => 0
  | i :: rest => match stepInst m 0 i with
    | none => 0
    | some (next, _) => paired S m i + pairedCount S next rest

private def Covered (S : Nat) (project : Poly → Port) (m : Mem) (gs : List Port) : Prop :=
  ∀ a v, 0 < a → a ≤ S → memGet m a = some v → InSpan portSpace gs (project v)

private theorem span_append_left {gs : List Port} (extra : List Port) {v : Port}
    (hv : InSpan portSpace gs v) : InSpan portSpace (gs ++ extra) v :=
  inSpan_mono portSpace gs (fun _ h => inSpan_mem portSpace _ (List.mem_append_left _ h)) hv

private theorem read_ports_length (S : Nat) (m : Mem) (project : Poly → Port) (as : List Nat) :
    ((as.filter (fun a => decide (S < a))).map
      (fun a => project ((memGet m a).getD []))).length = countGt S as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_map, countGt, b2n] at ih
    by_cases ha : S < a <;> simp [countGt, sumList, b2n, ha, ih, Nat.add_comm]

private theorem cover_after {S : Nat} {m next : Mem} {i : Inst} {c cn : Nat}
    (hs : stepInst m c i = some (next,cn)) {project : Poly → Port} {gs : List Port}
    (hc : Covered S project m gs)
    (hw : ∀ v, memGet next (instDst i) = some v → InSpan portSpace gs (project v)) :
    Covered S project next gs := by
  intro a v hpos hlo hv
  by_cases he : a = instDst i
  · exact hw v (he ▸ hv)
  · exact hc a v hpos hlo ((stepInst_other_eq hs he) ▸ hv)

private theorem gate_with_sources (project : Poly → Port)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    {seeds gs : List Port} (hseed : seeds ⊆ gs)
    {m next : Mem} {i : Inst} {c cn : Nat} (hs : stepInst m c i = some (next,cn))
    (hmul : MulPorts project seeds i m next)
    (hsrc : ∀ a v, a ∈ instSrcs i → memGet m a = some v → InSpan portSpace gs (project v)) :
    ∀ v, memGet next (instDst i) = some v → InSpan portSpace gs (project v) := by
  have hr : runOps m c [i] = some (next,cn) := by simp [runOps,hs]
  obtain ⟨hfinal,_⟩ := replay_ports project hadd hsub seeds gs hseed [i] [instDst i] hr (by
      intro pre j rest m₁ m₂ c₁ c₂ he hp ht
      cases pre with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at he
        obtain ⟨rfl,rfl⟩ := he
        simp only [runOps,Option.some.injEq,Prod.mk.injEq] at hp
        obtain ⟨rfl,rfl⟩ := hp
        rw [hs,Option.some.injEq,Prod.mk.injEq] at ht
        obtain ⟨rfl,_⟩ := ht
        exact hmul
      | cons first tail =>
        simp only [List.cons_append,List.cons.injEq] at he
        have hn := he.2
        cases tail <;> simp at hn) (by
      intro a ha v hv
      exact hsrc a v (by simpa [liveAt,readBeforeWrite] using ha) hv)
  exact hfinal _ (by simp)

private theorem gate_channels (S : Nat) (project : Poly → Port)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    {seeds gs : List Port} (hseed : seeds ⊆ gs)
    {m next : Mem} {i : Inst} {c cn : Nat} (hs : stepInst m c i = some (next,cn))
    (hmul : MulPorts project seeds i m next) (hc : Covered S project m gs) :
    ∃ extra : List Port, extra.length + paired S m i = countGt S (instSrcs i) ∧
      Covered S project next (gs ++ extra) ∧
      ∀ a v, a ∈ instSrcs i → memGet m a = some v → qOfPoly v = qZero →
        InSpan portSpace (gs ++ extra) (project v) := by
  classical
  by_cases hp : paired S m i = 0
  · let extra := ((instSrcs i).filter (fun a => decide (S < a))).map
        (fun a => project ((memGet m a).getD []))
    have hsrc : ∀ a v, a ∈ instSrcs i → memGet m a = some v →
        InSpan portSpace (gs ++ extra) (project v) := by
      intro a v ha hv
      by_cases hlo : a ≤ S
      · exact span_append_left extra (hc a v ((stepInst_srcs_pos hs).2 a ha).1 hlo hv)
      · apply inSpan_mem portSpace _
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨a, by simp [ha, Nat.lt_of_not_ge hlo], by simp [hv]⟩
    refine ⟨extra, by rw [hp, Nat.add_zero]; exact read_ports_length .., ?_, ?_⟩
    · apply cover_after hs (fun a v hp hlo hv => span_append_left extra (hc a v hp hlo hv))
      exact gate_with_sources project hadd hsub (fun _ h => List.mem_append_left _ (hseed h))
        hs hmul hsrc
    · exact fun a v ha hv _ => hsrc a v ha hv
  · have hpair : paired S m i = 1 ∧ countGt S (instSrcs i) = 2 ∧ stepPure m i = [] := by
      cases i with
      | copy | mul => simp [paired] at hp
      | add d a b | sub d a b =>
        simp [paired] at hp
        rcases hp with ⟨ha,hb,hp⟩
        exact ⟨by simp [paired,ha,hb,hp], by simp [instSrcs,countGt,ha,hb], hp⟩
    let extra := [project ((memGet next (instDst i)).getD [])]
    refine ⟨extra, by simp [extra,hpair.1,hpair.2], ?_, ?_⟩
    · apply cover_after hs (fun a v hp hlo hv => span_append_left extra (hc a v hp hlo hv))
      intro v hv
      exact inSpan_mem portSpace _ (List.mem_append_right _ (by simp [extra,hv]))
    · intro a v ha hv hq
      have hh := stepPure_mem ha hv hq
      rw [hpair.2.2] at hh
      simp at hh

private theorem replay (S : Nat) (project : Poly → Port)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (seeds : List Port) (post : List Inst)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (hgate : ∀ pre i rest m₁ m₂ c₁ c₂, post = pre ++ i :: rest →
      runOps m c pre = some (m₁,c₁) → stepInst m₁ c₁ i = some (m₂,c₂) →
      MulPorts project seeds i m₁ m₂)
    (gs : List Port) (hseed : seeds ⊆ gs) (hc : Covered S project m gs) :
    ∃ extra : List Port, extra.length + pairedCount S m post = countGt S (allSrcs post) ∧
      Covered S project f (gs ++ extra) ∧
      ∀ pre i rest m₁ c₁ a v, post = pre ++ i :: rest →
        runOps m c pre = some (m₁,c₁) → a ∈ instSrcs i → memGet m₁ a = some v →
        qOfPoly v = qZero → InSpan portSpace (gs ++ extra) (project v) := by
  induction post generalizing m c gs with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨[], rfl, by simpa using hc, ?_⟩
    intro pre i rest m₁ c₁ a v he
    cases pre <;> simp at he
  | cons i tail ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨next, cn⟩ := state
      rw [hs] at hr
      obtain ⟨extra, hlength, hcover, hpure⟩ := gate_channels S project hadd hsub hseed hs
        (hgate [] i tail m next c cn rfl rfl hs) hc
      obtain ⟨later, hlenTail, hcoverTail, hpureTail⟩ := ih hr (by
          intro pre j rest m₁ m₂ c₁ c₂ he hrun hstep
          exact hgate (i :: pre) j rest m₁ m₂ c₁ c₂ (by simp [he])
            (by simpa only [runOps,hs] using hrun) hstep)
        (gs ++ extra) (fun _ h => List.mem_append_left _ (hseed h)) hcover
      refine ⟨extra ++ later, ?_, by simpa only [List.append_assoc] using hcoverTail, ?_⟩
      · obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
        simp only [List.length_append, pairedCount, hs0, allSrcs, countGt, sumList_append] at *
        omega
      · intro pre j rest m₁ c₁ a v he hrun ha hv hq
        rw [← List.append_assoc]
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          obtain ⟨rfl,rfl⟩ := he
          simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
          obtain ⟨rfl,_⟩ := hrun
          exact span_append_left later (hpure a v ha hv hq)
        | cons k pre =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl,he⟩ := he
          exact hpureTail pre j rest m₁ c₁ a v he
            (by simpa only [runOps,hs] using hrun) ha hv hq

/-- Paired costly sums consume two physical reads but supply only one channel
    to the pure observations and projected outputs of the suffix. -/
theorem certified_paired_reads (p : Program) (post : List Inst) (S n : Nat)
    (project : Poly → Port)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (seeds : List Port)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (hout : ∀ a ∈ p.outputs, a ≥ 1)
    (hgate : ∀ pre i rest m₁ m₂ c₁ c₂, post = pre ++ i :: rest →
      runOps m c pre = some (m₁,c₁) → stepInst m₁ c₁ i = some (m₂,c₂) →
      MulPorts project seeds i m₁ m₂)
    (ws : List Port) (hlen : ws.length = n)
    (hpiv : ∀ i j, i < n → j < n → nthDef portSpace.zero ws i j = (i == j))
    (hcert : ∀ gs : List Port,
       (∀ a ∈ p.outputs, ∀ v, memGet f a = some v → InSpan portSpace gs (project v)) →
       (∀ pre i rest m₁ c₁ a v, post = pre ++ i :: rest →
        runOps m c pre = some (m₁,c₁) → a ∈ instSrcs i → memGet m₁ a = some v →
        qOfPoly v = qZero → InSpan portSpace gs (project v)) →
       ∀ w ∈ ws, InSpan portSpace gs w) :
    n + pairedCount S m post ≤ S + seeds.length + countGt S (allSrcs post) +
      exitReadsAbove S p := by
  let cheap := (List.range S).map (fun j => project ((memGet m (j+1)).getD []))
  let gs := cheap ++ seeds
  obtain ⟨extra, hlength, hcover, hpure⟩ := replay S project hadd hsub seeds post hr hgate
    gs (fun _ h => List.mem_append_right _ h) (by
      intro a v hpos hlo hv
      apply inSpan_mem portSpace _
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨a-1, List.mem_range.mpr (by omega), by
        have he : a - 1 + 1 = a := by omega
        simp [he,hv]⟩)
  let exits := ((p.outputs.filter (fun a => decide (S < a))).map
    (fun a => project ((memGet f a).getD [])))
  let all := (gs ++ extra) ++ exits
  have hfinal : ∀ a ∈ p.outputs, ∀ v, memGet f a = some v →
      InSpan portSpace all (project v) := by
    intro a ha v hv
    by_cases hlo : a ≤ S
    · exact span_append_left exits (hcover a v (hout a ha) hlo hv)
    · exact inSpan_mem portSpace _ (List.mem_append_right _
        (List.mem_map.mpr ⟨a, by simp [ha, Nat.lt_of_not_ge hlo], by simp [hv]⟩))
  have hdim := pivots_le_length portSpace all ws (fun j v => v j)
    (fun _ => rfl) (fun _ _ _ => rfl) (by simpa only [hlen] using hpiv)
    (hcert all hfinal (fun pre i rest m₁ c₁ a v he hp ha hv hq =>
      span_append_left exits (hpure pre i rest m₁ c₁ a v he hp ha hv hq)))
  have he := read_ports_length S f project p.outputs
  change exits.length = exitReadsAbove S p at he
  simp only [all, gs, cheap, List.length_append, List.length_map, List.length_range, hlen, he] at hdim
  omega

open Matmul4x4.Proofs.RankLossPivots

/-- There is a full pure-read cut where every costly quadratic pair requires
    a read in addition to the 35-channel cost of the ordinary rank-loss cut. -/
theorem rank_loss_paired_reads (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ pre head tail m c next c',
      p.ops = pre ++ head :: tail ∧
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c head = some (next,c') ∧
      (∀ u, InSpan linXorMod (pureReads m (head :: tail)) (unitVec u)) ∧
      (∃ u, ¬ InSpan linXorMod (pureReads next tail) (unitVec u)) ∧
      ∀ S, 35 + pairedCount S m (head :: tail) + countGt S (allSrcs pre) ≤
        S + opsReadsAbove S p + exitReadsAbove S p := by
  obtain ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hcol,hfull,u,hu⟩ :=
    Matmul4x4.Proofs.RankLossBoundary.boundary p hv
  refine ⟨pre,i,tail,m,c,next,c',hp,hr,hs,hfull,⟨u,hu⟩,?_⟩
  intro S
  obtain ⟨dual,hz,hadd,hkill,hunit⟩ :=
    Matmul4x4.Proofs.SuffixSeparator.separate_unit _ u hu
  obtain ⟨row,col,coord,hcols⟩ := four_contracted_outputs dual hz ⟨u,hunit⟩
  have hrpost : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps,hs] using ht
  have hd := runOps_preserves_validDeg pre hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  have hout := (collectOutputs_props p.outputs hcol).2.1
  let proj := rankLossProjection dual coord
  let seeds := [proj ((memGet next (instDst i)).getD [])]
  have hg := Matmul4x4.Proofs.RankLossGates.single_seed_gate dual coord hz hadd i tail hs hd hkill
  have hcut := certified_paired_reads p (i :: tail) S 36 proj
    (rankLossProjection_add dual coord hadd) (rankLossProjection_sub dual coord hadd)
    seeds hrpost hout hg witnesses witnesses_len witnesses_pivot (by
      intro gs hfinal hreads
      apply witnesses_span p hcol dual coord row col hcols _ hfull gs _ hfinal
      intro u' hu'
      obtain ⟨pre',i',rest,m₁,c₁,a,v,he,hp',ha,hv',hq,rfl⟩ := reads_source hrpost hu'
      have hspan := hreads pre' i' rest m₁ c₁ a v he hp' ha hv' hq
      have eq : proj v = linearPorts (lOfPoly v) := by
        funext j
        by_cases hj : j < 32
        · simp [proj, hj, rankLossProjection, linearPorts]
        · simp only [proj, rankLossProjection, linearPorts, dite_eq_right hj, hq]
          split
          · exact hz
          · rfl
      rwa [eq] at hspan)
  have htotal : opsReadsAbove S p = countGt S (allSrcs pre) + countGt S (allSrcs (i :: tail)) := by
    unfold opsReadsAbove
    rw [hp, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs]
  simp only [seeds, List.length_cons, List.length_nil] at hcut
  omega

/-- The ten-read equality branch admits no pre-cut high reads and no
    above-25 paired quadratic gates after the critical cut. -/
theorem ten_high_reads_pair_free (p : Program) (hv : ValidMatmul4x4 p)
    (hbudget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    ∃ pre head tail m c next c',
      p.ops = pre ++ head :: tail ∧
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c head = some (next,c') ∧
      (∀ u, InSpan linXorMod (pureReads m (head :: tail)) (unitVec u)) ∧
      (∃ u, ¬ InSpan linXorMod (pureReads next tail) (unitVec u)) ∧
      countGt 25 (allSrcs pre) = 0 ∧ pairedCount 25 m (head :: tail) = 0 := by
  obtain ⟨pre,head,tail,m,c,next,c',hops,hr,hs,hfull,hloss,hbound⟩ :=
    rank_loss_paired_reads p hv
  have h25 := hbound 25
  exact ⟨pre,head,tail,m,c,next,c',hops,hr,hs,hfull,hloss,by omega,by omega⟩

end Matmul4x4.Proofs.PairedReadChannels
