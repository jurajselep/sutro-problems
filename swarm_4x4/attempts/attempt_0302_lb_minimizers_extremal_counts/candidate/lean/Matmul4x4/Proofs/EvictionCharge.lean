import Matmul4x4.Proofs.RankLossBoundary
import Matmul4x4.Proofs.RankLossGates
import Matmul4x4.Proofs.RankLossPivots
import Matmul4x4.Proofs.SuffixSeparator

namespace Matmul4x4.Proofs.EvictionCharge

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.DependencyPaths
open Matmul4x4.Proofs.CutwidthM1 Matmul4x4.Proofs.RankLossPivots
open Matmul4x4.Proofs.RankLossGates Matmul4x4.Proofs.SuffixTrace
open Classical

private theorem dst_live_before {i : Inst} {tail : List Inst} {outs : List Nat}
    (h : instDst i ∈ liveAt (i :: tail) outs) : instDst i ∈ instSrcs i := by
  simpa [liveAt, readBeforeWrite, List.mem_append, List.mem_filter] using h

private theorem countGt_cons_of_gt {S a : Nat} (ha : S < a) (xs : List Nat) :
    countGt S (a :: xs) = 1 + countGt S xs := by
  simp [countGt, b2n, ha]

private theorem countGt_permutation (S : Nat) {xs ys : List Nat} (h : xs.Perm ys) :
    countGt S xs = countGt S ys := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    simp only [countGt, sumList_cons] at ih ⊢
    rw [ih]
  | swap x y l => simp [countGt]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem charge_with_hole_or_new_read (S : Nat) (p : Program) (i : Inst)
    (tail : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c (i :: tail) = some (f,cf))
    (hout : ∀ a ∈ p.outputs, a ≥ 1)
    (hnew : instDst i ∈ liveAt tail p.outputs)
    (hbad : S < instDst i ∨ instDst i ∉ instSrcs i) :
    (liveTau (i :: tail) p.outputs).length + 1 ≤
      S + countGt S (allSrcs (i :: tail)) + exitReadsAbove S p := by
  let d := instDst i
  let xs := allSrcs (i :: tail) ++ p.outputs
  let live := liveTau (i :: tail) p.outputs
  have hsub : ∀ a ∈ live, a ∈ xs := fun a ha =>
    liveAt_sub_allSrcs_append_outs _ _ ((mem_dedupNat _).mp ha)
  have hpos : ∀ a ∈ xs, a ≥ 1 := by
    intro a ha
    rcases List.mem_append.mp ha with hi | ho
    · exact allSrcs_pos_of_runOps _ hr a hi
    · exact hout a ho
  have hd : d ∈ allSrcs tail ++ p.outputs := liveAt_sub_allSrcs_append_outs _ _ hnew
  have hxs : xs = instSrcs i ++ (allSrcs tail ++ p.outputs) := by
    simp [xs, allSrcs, List.append_assoc]
  have hdx : d ∈ xs := hxs ▸ List.mem_append_right (instSrcs i) hd
  have hcharge : live.length + 1 ≤ S + countGt S xs := by
    rcases hbad with hhigh | hnosrc
    · let rest := (allSrcs tail ++ p.outputs).erase d
      let remaining := instSrcs i ++ rest
      have hperm : xs.Perm (d :: remaining) := by
        rw [hxs]
        exact ((List.perm_cons_erase hd).append_left _).trans (List.perm_middle)
      have hsub' : ∀ a ∈ live, a ∈ remaining := by
        intro a ha
        by_cases he : a = d
        · subst a
          exact List.mem_append_left _ (dst_live_before ((mem_dedupNat _).mp ha))
        · have hm := hsub a ha
          rw [hxs, List.mem_append] at hm
          exact hm.elim (List.mem_append_left _) (fun h =>
            List.mem_append_right _ ((List.mem_erase_of_ne he).mpr h))
      have llen : live.length ≤ (dedupNat remaining).length :=
        noDup_sublist_le 0 (noDup_dedupNat _) (fun a ha => (mem_dedupNat _).mpr (hsub' a ha))
      have hbound := countGt_ge_sub S (dedupNat remaining) (by
        intro a ha
        exact hpos a (hperm.mem_iff.mpr (List.Mem.tail _ ((mem_dedupNat _).mp ha))))
        (noDup_dedupNat _)
      have hcount := countGt_dedupNat_le S remaining
      have heq := countGt_permutation S hperm
      rw [countGt_cons_of_gt hhigh] at heq
      omega
    · have hnlive : d ∉ live := fun ha => hnosrc (dst_live_before ((mem_dedupNat _).mp ha))
      have llen : (d :: live).length ≤ (dedupNat xs).length := by
        apply noDup_sublist_le 0 (xs := d :: live) (ys := dedupNat xs)
          ⟨hnlive, noDup_dedupNat _⟩
        intro a ha
        exact (mem_dedupNat _).mpr ((List.mem_cons.mp ha).elim (fun e => e ▸ hdx) (hsub a))
      have hbound := countGt_ge_sub S (dedupNat xs)
        (fun a ha => hpos a ((mem_dedupNat _).mp ha)) (noDup_dedupNat _)
      have hcount := countGt_dedupNat_le S xs
      simp only [List.length_cons] at llen
      omega
  simpa [live, xs, countGt_append, exitReadsAbove, Nat.add_assoc] using hcharge

/-- The critical product needs a seed only when the written version survives
    into the backwards live set. -/
private theorem critical_width (p : Program) (i : Inst) (tail : List Inst)
    {m next f : Mem} {c cn cf : Nat}
    (hs : stepInst m c i = some (next,cn))
    (ht : runOps next cn tail = some (f,cf))
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hdeg : ∀ a v, memGet m a = some v → ValidDeg v)
    (hfull : ∀ u, InSpan linXorMod (pureReads m (i :: tail)) (unitVec u))
    (hmiss : ∃ u, ¬ InSpan linXorMod (pureReads next tail) (unitVec u)) :
    let needsSeed := isMulInst i = true ∧ instDst i ∈ liveAt tail p.outputs
    36 ≤ (liveTau (i :: tail) p.outputs).length + (if needsSeed then 1 else 0) := by
  classical
  obtain ⟨u, hu⟩ := hmiss
  obtain ⟨dual,hz,hadd,hkill,hunit⟩ := SuffixSeparator.separate_unit _ u hu
  obtain ⟨row,col,coord,hcols⟩ := four_contracted_outputs dual hz ⟨u,hunit⟩
  let proj := rankLossProjection dual coord
  let cut := (liveTau (i :: tail) p.outputs).map (fun a => proj ((memGet m a).getD []))
  let needsSeed := isMulInst i = true ∧ instDst i ∈ liveAt tail p.outputs
  let seed := proj ((memGet next (instDst i)).getD [])
  let seeds := if needsSeed then [seed] else []
  let gs := cut ++ seeds
  have hstart : ∀ a ∈ liveAt (i :: tail) p.outputs, ∀ v,
      memGet m a = some v → InSpan portSpace gs (proj v) := by
    intro a ha v hv
    apply inSpan_mem portSpace gs
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨a, (mem_dedupNat _).mpr ha, by simp [hv]⟩
  have hseed : seeds ⊆ gs := fun _ h => List.mem_append_right _ h
  have hzero : ∀ pre j rest m₁ m₂ c₁ c₂,
      tail = pre ++ j :: rest → runOps next cn pre = some (m₁,c₁) →
      stepInst m₁ c₁ j = some (m₂,c₂) → MulPorts proj seeds j m₁ m₂ := by
    intro pre j rest m₁ m₂ c₁ c₂ he hp hj hm v hv
    cases j with
    | mul d s t =>
      have hprefixDeg := runOps_preserves_validDeg pre hp (stepInst_preserves_validDeg hdeg hs)
      have heq := RankLossGates.product_projects_zero dual coord hz hadd hprefixDeg hj
        (fun a w ha hw hq => hkill _ (he ▸ SuffixTrace.read_mem pre rest hp hj ha hw hq)) hv
      change InSpan portSpace seeds (rankLossProjection dual coord v)
      rw [heq]
      exact inSpan_zero portSpace seeds
    | add | sub | copy => contradiction
  have hsrc : ∀ a v, a ∈ instSrcs i → memGet m a = some v → InSpan portSpace gs (proj v) :=
    fun a v ha hv => hstart a (mem_liveAt_of_src tail p.outputs ha) v hv
  obtain ⟨hfinal, htail⟩ := replay_ports proj
    (rankLossProjection_add dual coord hadd) (rankLossProjection_sub dual coord hadd)
    seeds gs hseed tail p.outputs ht hzero (by
      intro a ha v hv
      by_cases he : a = instDst i
      · subst a
        apply DependencyPaths.step_project proj
          (rankLossProjection_add dual coord hadd) (rankLossProjection_sub dual coord hadd)
          seeds gs hseed hs _ hsrc hv
        intro hm w hw
        apply inSpan_mem portSpace seeds
        have h : needsSeed := ⟨hm,ha⟩
        rw [show seeds = [seed] by simp [seeds, h]]
        simp [seed, hw]
      · exact hstart a (mem_liveAt_of_ne_dst tail p.outputs ha he) v
          (by rwa [stepInst_other_eq hs he] at hv))
  have hpure : ∀ x ∈ pureReads m (i :: tail), InSpan portSpace gs (linearPorts x) := by
    intro x hx
    rw [pureReads_cons hs] at hx
    obtain ⟨a,v,hv,hq,hl,hspan⟩ : ∃ a v, (∃ m', memGet m' a = some v) ∧
        qOfPoly v = qZero ∧ lOfPoly v = x ∧ InSpan portSpace gs (proj v) := by
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨a,v,ha,hv,hq,hl⟩ := stepPure_iff.mp h
        exact ⟨a,v,⟨m,hv⟩,hq,hl,hsrc a v ha hv⟩
      · obtain ⟨pre,j,rest,m₁,c₁,a,v,he,hp,ha,hv,hq,hl⟩ := reads_source ht h
        exact ⟨a,v,⟨m₁,hv⟩,hq,hl,htail pre j rest m₁ c₁ a v he hp ha hv⟩
    have he : proj v = linearPorts x := by
      funext j
      by_cases hj : j < 32
      · simp [proj, rankLossProjection, linearPorts, hj, hl]
      · simp only [proj, rankLossProjection, linearPorts, dite_eq_right hj, hq]
        split
        · exact hz
        · rfl
    exact he ▸ hspan
  have hdim := pivots_le_length portSpace gs witnesses (fun j v => v j)
    (fun _ => rfl) (fun _ _ _ => rfl) (by simpa [witnesses_len] using witnesses_pivot)
    (witnesses_span p hcol dual coord row col hcols _ hfull gs hpure hfinal)
  simp only [witnesses_len, gs, cut, List.length_append, List.length_map] at hdim
  by_cases h : needsSeed <;> simpa [needsSeed, seeds, h] using hdim

private theorem countGt_length (S : Nat) (xs : List Nat) :
    countGt S xs = (xs.filter (fun a => decide (S < a))).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : S < a
    · rw [countGt_cons_of_gt ha, List.filter_cons]
      simp [ha, ih, Nat.add_comm]
    · rw [List.filter_cons]
      simp [ha, countGt, sumList_cons, b2n] at ih ⊢
      exact ih

private theorem high_reads_distinct (S : Nat) (xs : List Nat)
    (hcount : countGt S (dedupNat xs) = countGt S xs) :
    (xs.filter (fun a => decide (S < a))).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases ha : S < a
    · have hn : a ∉ xs := by
        intro hm
        have hle := countGt_dedupNat_le S xs
        simp only [dedupNat, decide_eq_true hm, ite_true, countGt_cons_of_gt ha] at hcount
        omega
      simp only [dedupNat, decide_eq_false hn, Bool.false_eq_true, ite_false,
        countGt_cons_of_gt ha] at hcount
      simp [ha, hn, ih (by omega)]
    · have hstep (ys : List Nat) : countGt S (a :: ys) = countGt S ys := by
        simp [countGt, sumList_cons, b2n, ha]
      have hbare : countGt S (dedupNat xs) = countGt S xs := by
        by_cases hm : a ∈ xs
        · simpa [dedupNat, hm, hstep] using hcount
        · simpa [dedupNat, hm, hstep] using hcount
      simpa [List.filter_cons, ha] using ih hbare

private theorem exact_live_read_set (S : Nat) (p : Program) (post : List Inst)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (hout : ∀ a ∈ p.outputs, a ≥ 1)
    (hwidth : (liveTau post p.outputs).length = 35)
    (hS : S ≤ 35)
    (hbudget : countGt S (allSrcs post) + exitReadsAbove S p ≤ 35 - S) :
    (∀ a, 1 ≤ a → a ≤ S → a ∈ liveAt post p.outputs) ∧
      ((allSrcs post ++ p.outputs).filter (fun a => decide (S < a))).Nodup ∧
      (∀ a, S < a → a ∈ allSrcs post ++ p.outputs → a ∈ liveAt post p.outputs) := by
  let live := liveTau post p.outputs
  let xs := allSrcs post ++ p.outputs
  let dd := dedupNat xs
  have hsub : ∀ a ∈ live, a ∈ xs := fun a ha =>
    liveAt_sub_allSrcs_append_outs _ _ ((mem_dedupNat _).mp ha)
  have hpos : ∀ a ∈ live, a ≥ 1 := by
    intro a ha
    rcases List.mem_append.mp (hsub a ha) with hi | ho
    · exact allSrcs_pos_of_runOps post hr a hi
    · exact hout a ho
  have hwidth' : live.length = 35 := hwidth
  have hbudget' : countGt S xs ≤ 35 - S := by
    simpa [xs, countGt_append, exitReadsAbove] using hbudget
  have hle : countGt S live ≤ countGt S dd := by
    simp only [countGt_length]
    apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _))
    intro a ha
    obtain ⟨hl,hhigh⟩ := List.mem_filter.mp ha
    exact List.mem_filter.mpr ⟨(mem_dedupNat _).mpr (hsub a hl), hhigh⟩
  have hcount := countGt_dedupNat_le S xs
  change countGt S dd ≤ countGt S xs at hcount
  have hlow := countGt_ge_sub S live hpos (noDup_dedupNat _)
  constructor
  · intro a ha hcheap
    apply Classical.byContradiction
    intro hn
    have hnlive : a ∉ live := fun h => hn ((mem_dedupNat _).mp h)
    have hnd : NoDup (a :: live) := ⟨hnlive, noDup_dedupNat _⟩
    have he := countGt_ge_sub S (a :: live) (by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact ha
      · exact hpos b h) hnd
    have hn' : ¬ S < a := by omega
    simp only [List.length_cons, countGt, sumList_cons, decide_eq_false hn', b2n, Bool.false_eq_true, ite_false, Nat.zero_add] at he
    change live.length + 1 - S ≤ countGt S live at he
    omega
  · refine ⟨high_reads_distinct S xs (by change countGt S dd = countGt S xs; omega), ?_⟩
    intro a ha hread
    apply Classical.byContradiction
    intro hn
    have hnlive : a ∉ live := fun h => hn ((mem_dedupNat _).mp h)
    have hnd : NoDup (a :: live) := ⟨hnlive, noDup_dedupNat _⟩
    have he : countGt S (a :: live) ≤ countGt S dd := by
      simp only [countGt_length]
      apply noDup_sublist_le 0 (noDup_filter _ hnd)
      intro b hb
      obtain ⟨hb,hhigh⟩ := List.mem_filter.mp hb
      have hx := (List.mem_cons.mp hb).elim (fun e => e ▸ hread) (hsub b)
      exact List.mem_filter.mpr ⟨(mem_dedupNat _).mpr hx, hhigh⟩
    rw [countGt_cons_of_gt ha] at he
    omega

/-- Saturating the high-read budget forces a live multiplication that overwrites
    one of its own cheap operands. Its old destination is read at this very
    instruction, and its new version must reach a later read or the exit. -/
theorem tight_boundary (p : Program) (hv : ValidMatmul4x4 p)
    (S : Nat) (hS : S ≤ 35)
    (htight : opsReadsAbove S p + exitReadsAbove S p ≤ 35 - S) :
    ∃ pre i tail m c next cn f cf,
      p.ops = pre ++ i :: tail ∧
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c i = some (next,cn) ∧ runOps next cn tail = some (f,cf) ∧
      (∀ u, InSpan linXorMod (pureReads m (i :: tail)) (unitVec u)) ∧
      (∃ u, ¬ InSpan linXorMod (pureReads next tail) (unitVec u)) ∧
      (liveTau (i :: tail) p.outputs).length = 35 ∧
      countGt S (allSrcs pre) = 0 ∧ isMulInst i = true ∧
      instDst i ∈ instSrcs i ∧ instDst i ≤ S ∧ instDst i ∈ liveAt tail p.outputs ∧
      (∀ a, 1 ≤ a → a ≤ S → a ∈ liveAt (i :: tail) p.outputs) ∧
      ((allSrcs (i :: tail) ++ p.outputs).filter (fun a => decide (S < a))).Nodup ∧
      (∀ a, S < a → a ∈ allSrcs (i :: tail) ++ p.outputs → a ∈ liveAt (i :: tail) p.outputs) ∧
      (∀ T, countGt T (allSrcs pre) + (if T < instDst i then 36 else 35) ≤
        T + (opsReadsAbove T p + exitReadsAbove T p)) := by
  obtain ⟨pre,i,tail,m,c,next,cn,f,cf,hp,hr,hs,ht,hcol,hfull,hmiss⟩ :=
    RankLossBoundary.boundary p hv
  have hdeg := runOps_preserves_validDeg pre hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  have hout := (collectOutputs_props p.outputs hcol).2.1
  have hrun : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps,hs] using ht
  have hwidth := critical_width p i tail hs ht hcol hdeg hfull hmiss
  have hcharge := suffix_exit_reads_ge S p (i :: tail) hrun hout
  have htotal : opsReadsAbove S p =
      countGt S (allSrcs pre) + countGt S (allSrcs (i :: tail)) := by
    unfold opsReadsAbove
    rw [hp, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs]
  have hseed : isMulInst i = true ∧ instDst i ∈ liveAt tail p.outputs := by
    apply Classical.byContradiction
    intro hn
    simp [hn] at hwidth
    omega
  simp [hseed] at hwidth
  have hdst : instDst i ∈ instSrcs i ∧ instDst i ≤ S := by
    apply Classical.byContradiction
    intro hn
    have hbad : S < instDst i ∨ instDst i ∉ instSrcs i := by
      by_cases hd : instDst i ≤ S
      · exact Or.inr (fun hs' => hn ⟨hs',hd⟩)
      · exact Or.inl (Nat.lt_of_not_ge hd)
    have hmore := charge_with_hole_or_new_read S p i tail hrun hout hseed.2 hbad
    omega
  have hlen : (liveTau (i :: tail) p.outputs).length = 35 := by omega
  have hreads := exact_live_read_set S p (i :: tail) hrun hout hlen hS (by omega)
  refine ⟨pre,i,tail,m,c,next,cn,f,cf,hp,hr,hs,ht,hfull,hmiss,hlen,by omega,
    hseed.1,hdst.1,hdst.2,hseed.2,hreads.1,hreads.2.1,hreads.2.2,?_⟩
  intro T
  have htotalT : opsReadsAbove T p =
      countGt T (allSrcs pre) + countGt T (allSrcs (i :: tail)) := by
    unfold opsReadsAbove
    rw [hp, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs]
  by_cases hT : T < instDst i
  · have hmore := charge_with_hole_or_new_read T p i tail hrun hout hseed.2 (Or.inl hT)
    simp only [hT, ite_true]
    omega
  · have hbase := suffix_exit_reads_ge T p (i :: tail) hrun hout
    simp only [hT, ite_false]
    omega

/-- The address budget follows even when its equality case is possible. -/
theorem rank_loss_reads (p : Program) (hv : ValidMatmul4x4 p) (S : Nat) :
    35 - S ≤ opsReadsAbove S p + exitReadsAbove S p := by
  by_cases hS : S ≤ 35
  · by_cases h : 35 - S ≤ opsReadsAbove S p + exitReadsAbove S p
    · exact h
    · obtain ⟨_,i,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hd,_,_,_,_,hbudget⟩ :=
        tight_boundary p hv S hS (by omega)
      have hbase := hbudget.2 S
      have hn : ¬ S < instDst i := by omega
      simp only [hn, ite_false] at hbase
      omega
  · omega

#print axioms tight_boundary
#print axioms rank_loss_reads

end Matmul4x4.Proofs.EvictionCharge
