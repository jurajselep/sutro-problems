import Matmul4x4.Proofs.CutwidthM1
import Matmul4x4.Proofs.RankLossResult

namespace Matmul4x4.Proofs.DisplacedDemand

open Matmul4x4.Spec Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.SpaceTime
open Matmul4x4.Proofs.CutwidthM1

/-- Read-before-write demand obtained by keeping only instructions whose destination
    is demanded by the remaining instructions or final reads. -/
def demand (outs : List Nat) : List Inst → List Nat
  | [] => outs
  | i :: tail =>
    let after := demand outs tail
    if instDst i ∈ after then
      instSrcs i ++ after.filter (fun a => a != instDst i)
    else after

/-- A read of a cut version is either a read at a demanded instruction
    before any intervening write to the address, or an untouched exit read. -/
def CutUse (outs : List Nat) (suffix : List Inst) (a : Nat) : Prop :=
  (∃ pre i tail, suffix = pre ++ i :: tail ∧ a ∉ pre.map instDst ∧
    instDst i ∈ demand outs tail ∧ a ∈ instSrcs i) ∨
  (a ∈ outs ∧ a ∉ suffix.map instDst)

theorem demand_iff_cutUse (outs : List Nat) (suffix : List Inst) (a : Nat) :
    a ∈ demand outs suffix ↔ CutUse outs suffix a := by
  induction suffix with
  | nil => simp [demand, CutUse]
  | cons i tail ih =>
    have decomp : CutUse outs (i :: tail) a ↔
        (instDst i ∈ demand outs tail ∧ a ∈ instSrcs i) ∨
        (a ≠ instDst i ∧ CutUse outs tail a) := by
      unfold CutUse
      constructor
      · rintro (⟨pre, j, rest, he, hpre, hj, hs⟩ | ⟨hout, hnone⟩)
        · cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact Or.inl ⟨hj, hs⟩
          | cons k pre =>
            simp only [List.cons_append, List.cons.injEq] at he
            obtain ⟨rfl, he⟩ := he
            simp only [List.map_cons, List.mem_cons, not_or] at hpre
            exact Or.inr ⟨hpre.1, Or.inl ⟨pre, j, rest, he, hpre.2, hj, hs⟩⟩
        · simp only [List.map_cons, List.mem_cons, not_or] at hnone
          exact Or.inr ⟨hnone.1, Or.inr ⟨hout, hnone.2⟩⟩
      · rintro (⟨hd, hs⟩ | ⟨hne, ⟨pre, j, rest, he, hpre, hj, hs⟩ | ⟨hout, hnone⟩⟩)
        · exact Or.inl ⟨[], i, tail, rfl, by simp, hd, hs⟩
        · exact Or.inl ⟨i :: pre, j, rest, by simp [he], by simp [hne, hpre], hj, hs⟩
        · exact Or.inr ⟨hout, by simp [hne, hnone]⟩
    rw [decomp, ← ih, demand]
    by_cases hd : instDst i ∈ demand outs tail
    · simp [hd, and_comm]
    · simp only [hd, ite_false, false_and, false_or]
      exact ⟨fun h => ⟨fun e => hd (e ▸ h), h⟩, And.right⟩

private theorem unwritten {pre : List Inst} {m n : Mem} {c cn a : Nat}
    (hp : runOps m c pre = some (n, cn)) (ha : a ∉ pre.map instDst) :
    memGet n a = memGet m a := by
  induction pre generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hp
    rw [hp.1]
  | cons i pre ih =>
    simp only [runOps] at hp
    cases hs : stepInst m c i with
    | none => simp [hs] at hp
    | some state =>
      obtain ⟨next, cost⟩ := state
      simp only [hs] at hp
      simp only [List.map_cons, List.mem_cons, not_or] at ha
      exact (ih hp ha.2).trans (stepInst_other_eq hs ha.1)

/-- A version demanded at the cut is read with its cut value on a
    live use, even if the same instruction also writes that address. -/
theorem read_cut_version {outs : List Nat} {suffix : List Inst}
    {m f : Mem} {c cf a : Nat} {v : Poly}
    (hr : runOps m c suffix = some (f, cf)) (hd : a ∈ demand outs suffix)
    (hv : memGet m a = some v) :
    (∃ pre i tail before cb, suffix = pre ++ i :: tail ∧
      runOps m c pre = some (before, cb) ∧ a ∉ pre.map instDst ∧
      instDst i ∈ demand outs tail ∧ a ∈ instSrcs i ∧ memGet before a = some v) ∨
    (a ∈ outs ∧ a ∉ suffix.map instDst ∧ memGet f a = some v) := by
  rcases (demand_iff_cutUse outs suffix a).mp hd with
    ⟨pre, i, tail, he, hne, hi, ha⟩ | ⟨hout, hne⟩
  · rw [he] at hr
    obtain ⟨before, cb, hp, _⟩ := Matmul4x4.Proofs.LoomisWhitney.runOps_append pre (i :: tail) hr
    exact Or.inl ⟨pre, i, tail, before, cb, he, hp, hne, hi, ha, (unwritten hp hne).trans hv⟩
  · exact Or.inr ⟨hout, hne, (unwritten hr hne).trans hv⟩

private theorem demand_append (outs : List Nat) (pre tail : List Inst) :
    demand outs (pre ++ tail) = demand (demand outs tail) pre := by
  induction pre with
  | nil => rfl
  | cons i pre ih => simp only [List.cons_append, demand, ih]

private theorem demand_src {outs : List Nat} {i : Inst} {tail : List Inst} {a : Nat}
    (hi : instDst i ∈ demand outs tail) (ha : a ∈ instSrcs i) :
    a ∈ demand outs (i :: tail) := by
  simp [demand, hi, ha]

private theorem demand_keep {outs : List Nat} {i : Inst} {tail : List Inst} {a : Nat}
    (ha : a ∈ demand outs tail) (hne : a ≠ instDst i) :
    a ∈ demand outs (i :: tail) := by
  by_cases h : instDst i ∈ demand outs tail <;> simp [demand, h, ha, hne]

def HasMark (mark : Poly → Prop) (m : Mem) (as : List Nat) : Prop :=
  ∃ a ∈ as, ∃ v, memGet m a = some v ∧ mark v

/-- A marked result of a demanded instruction with no marked source. -/
def CreatesMark (mark : Poly → Prop) (outs : List Nat) (ops : List Inst)
    (m : Mem) (c : Nat) : Prop :=
  ∃ pre i tail before after cb ca,
    ops = pre ++ i :: tail ∧ runOps m c pre = some (before, cb) ∧
    stepInst before cb i = some (after, ca) ∧ instDst i ∈ demand outs tail ∧
    HasMark mark after [instDst i] ∧ ¬HasMark mark before (instSrcs i)

theorem mark_origin (mark : Poly → Prop) (outs : List Nat) (ops : List Inst)
    {m f : Mem} {c cf : Nat} (hr : runOps m c ops = some (f, cf))
    (hm : HasMark mark f outs) :
    HasMark mark m (demand outs ops) ∨ CreatesMark mark outs ops m c := by
  classical
  induction ops generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    exact Or.inl (hr.1.symm ▸ hm)
  | cons i tail ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨next, cn⟩ := state
      simp only [hs] at hr
      rcases ih hr with ⟨a, ha, v, hv, hmark⟩ | ⟨pre, j, rest, b, n, cb, ca, he, hp, hj, hdst, hv, hn⟩
      · by_cases h : a = instDst i
        · subst a
          by_cases hsrc : HasMark mark m (instSrcs i)
          · obtain ⟨s, hms, w, hw, hmarkw⟩ := hsrc
            exact Or.inl ⟨s, demand_src ha hms, w, hw, hmarkw⟩
          · exact Or.inr ⟨[], i, tail, m, next, c, cn, rfl, rfl, hs, ha,
              ⟨_, by simp, v, hv, hmark⟩, hsrc⟩
        · exact Or.inl ⟨a, demand_keep ha h, v, (stepInst_other_eq hs h).symm.trans hv, hmark⟩
      · exact Or.inr ⟨i :: pre, j, rest, b, n, cb, ca, by simp [he],
          by simpa only [runOps, hs] using hp, hj, hdst, hv, hn⟩

/-- A later live operand can carry a polynomial that has disappeared from
    cheap live cells only via a preexisting expensive version or a new
    arithmetic generation. The expensive version is read before it is written
    and the read can itself be at a later output address. -/
theorem later_mark_after_displacement
    (mark : Poly → Prop) (outs : List Nat) (S : Nat)
    {m mid f : Mem} {c cm cf : Nat} (pre : List Inst) (i : Inst) (tail : List Inst)
    (hp : runOps m c pre = some (mid, cm))
    (hr : runOps m c (pre ++ i :: tail) = some (f, cf))
    (hi : instDst i ∈ demand outs tail)
    (hlater : HasMark mark mid (instSrcs i))
    (hcheap : ∀ a ∈ demand outs (pre ++ i :: tail), a ≤ S →
      ∀ v, memGet m a = some v → ¬mark v) :
    (∃ a v, S < a ∧ memGet m a = some v ∧ mark v ∧
      ((∃ cut j rest before cb, pre ++ i :: tail = cut ++ j :: rest ∧
        runOps m c cut = some (before, cb) ∧ a ∉ cut.map instDst ∧
        instDst j ∈ demand outs rest ∧ a ∈ instSrcs j ∧ memGet before a = some v) ∨
      (a ∈ outs ∧ a ∉ (pre ++ i :: tail).map instDst ∧ memGet f a = some v))) ∨
    CreatesMark mark (demand outs (i :: tail)) pre m c := by
  obtain ⟨a, ha, v, hv, hm⟩ := hlater
  rcases mark_origin mark (demand outs (i :: tail)) pre hp
      ⟨a, demand_src hi ha, v, hv, hm⟩ with ⟨b, hb, w, hw, hn⟩ | hnew
  · rw [← demand_append] at hb
    exact Or.inl ⟨b, w, Nat.lt_of_not_ge (fun hs => hcheap b hb hs w hw hn),
      hw, hn, read_cut_version hr hb hw⟩
  · exact Or.inr hnew

theorem copy_does_not_create {mark : Poly → Prop} {m next : Mem} {c cn d s : Nat}
    (hs : stepInst m c (.copy d s) = some (next, cn))
    (hm : HasMark mark next [d]) : HasMark mark m [s] := by
  obtain ⟨a, ha, v, hv, hm⟩ := hm
  simp only [List.mem_singleton] at ha
  subst a
  obtain ⟨w, hw, he⟩ := stepInst_copy_inv hs
  rw [he, memGet_memSet_eq, Option.some.injEq] at hv
  exact ⟨s, by simp, w, hw, hv ▸ hm⟩

theorem demand_mono {small large : List Nat} (h : small ⊆ large) (ops : List Inst) :
    demand small ops ⊆ demand large ops := by
  induction ops with
  | nil => exact h
  | cons i tail ih =>
    intro a ha
    by_cases hs : instDst i ∈ demand small tail
    · have hl := ih hs
      simp only [demand, hs, hl, ite_true, List.mem_append, List.mem_filter] at ha ⊢
      exact ha.imp id (fun ⟨hm, hf⟩ => ⟨ih hm, hf⟩)
    · have ha' : a ∈ demand small tail := by simpa [demand, hs] using ha
      exact demand_keep (ih ha') (fun he => hs (he ▸ ha'))

/-- If a later live cheap cell carries the mark, the expensive cut version
    must be read before that later boundary. This locates the charge strictly
    before any budget counted on the suffix of the later boundary. -/
theorem cheap_recovery_before_cut
    (mark : Poly → Prop) (outs : List Nat) (S : Nat)
    {m mid : Mem} {c cm target : Nat} {v : Poly} (pre tail : List Inst)
    (hp : runOps m c pre = some (mid, cm))
    (htarget : target ∈ demand outs tail) (hsmall : target ≤ S)
    (hv : memGet mid target = some v) (hm : mark v)
    (hcheap : ∀ a ∈ demand outs (pre ++ tail), a ≤ S →
      ∀ w, memGet m a = some w → ¬mark w) :
    (∃ a w cut j rest before cb, S < a ∧ mark w ∧ memGet m a = some w ∧
      pre = cut ++ j :: rest ∧ runOps m c cut = some (before, cb) ∧
      a ∉ cut.map instDst ∧ a ∈ instSrcs j ∧ memGet before a = some w) ∨
    CreatesMark mark [target] pre m c := by
  classical
  rcases mark_origin mark [target] pre hp ⟨target, by simp, v, hv, hm⟩ with
    ⟨a, ha, w, hw, hm'⟩ | hcreate
  · have hfull : a ∈ demand outs (pre ++ tail) := by
      rw [demand_append]
      apply demand_mono (small := [target]) _ pre ha
      intro a ha
      simpa using (show a = target from List.mem_singleton.mp ha) ▸ htarget
    have habove : S < a := Nat.lt_of_not_ge (fun hb => hcheap a hfull hb w hw hm')
    rcases read_cut_version hp ha hw with ⟨cut, j, rest, before, cb, he, hrun, hne, _, hsrc, hval⟩ |
      ⟨hexit, _, _⟩
    · exact Or.inl ⟨a, w, cut, j, rest, before, cb, habove, hm', hw, he, hrun, hne, hsrc, hval⟩
    · have he := List.mem_singleton.mp hexit
      omega
  · exact Or.inr hcreate

open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.FourUse Matmul4x4.Proofs.LoomisWhitney

private theorem linear_mark_source (dual : LinVec → Bool)
    (hz : dual vZero = false) (hadd : ∀ x y, dual (vAdd x y) = (dual x ^^ dual y))
    {i : Inst} {m next : Mem} {c cn : Nat}
    (hs : stepInst m c i = some (next, cn))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hm : HasMark (fun v => dual (lOfPoly v) = true) next [instDst i]) :
    HasMark (fun v => dual (lOfPoly v) = true) m (instSrcs i) := by
  cases i with
  | copy d s => exact copy_does_not_create hs hm
  | mul d s t =>
    obtain ⟨a, ha, v, hv, hp⟩ := hm
    simp only [List.mem_singleton] at ha
    subst a
    obtain ⟨x, y, z, hx, hy, hmul, he⟩ := stepInst_mul_inv hs
    simp only [instDst, he, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    rw [(polyMulChecked_props (hd s x hx) (hd t y hy) hmul).2.1, hz] at hp
    contradiction
  | add d s t | sub d s t =>
    obtain ⟨a, ha, v, hv, hp⟩ := hm
    simp only [List.mem_singleton] at ha
    subst a
    obtain ⟨x, y, hx, hy, he⟩ := by first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
    simp only [instDst, he, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    first | rw [lOfPoly_polyAdd, hadd] at hp | rw [lOfPoly_polySub, hadd] at hp
    by_cases h : dual (lOfPoly x) = true
    · exact ⟨s, by simp [instSrcs], x, hx, h⟩
    · have hx0 : dual (lOfPoly x) = false := Bool.eq_false_iff.mpr h
      rw [hx0] at hp
      exact ⟨t, by simp [instSrcs], y, hy, by simpa using hp⟩

private theorem countGt_pos {S a : Nat} {xs : List Nat}
    (ha : a ∈ xs) (hs : S < a) : 1 ≤ countGt S xs := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | hm
    · simp only [countGt, sumList_cons, hs, b2n, decide_true, ite_true]
      omega
    · have := ih hm
      simp only [countGt, sumList_cons] at *
      omega

/-- Recovery of a lost linear character into a demanded cheap cell forces
    an expensive read strictly before that cell's boundary. The suffix's
    expensive read count can be charged separately. -/
theorem separated_recovery_charge
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (hadd : ∀ x y, dual (vAdd x y) = (dual x ^^ dual y))
    (outs : List Nat) (S : Nat) {m mid : Mem} {c cm target : Nat} {v : Poly}
    (pre tail : List Inst) (hp : runOps m c pre = some (mid, cm))
    (hd : ∀ a w, memGet m a = some w → ValidDeg w)
    (htarget : target ∈ demand outs tail) (hsmall : target ≤ S)
    (hv : memGet mid target = some v) (hm : dual (lOfPoly v) = true)
    (hcheap : ∀ a ∈ demand outs (pre ++ tail), a ≤ S →
      ∀ w, memGet m a = some w → dual (lOfPoly w) = false) :
    1 + countGt S (allSrcs tail) ≤ countGt S (allSrcs (pre ++ tail)) := by
  rcases cheap_recovery_before_cut (fun w => dual (lOfPoly w) = true) outs S pre tail hp
      htarget hsmall hv hm (fun a ha hsmall w hw => by simp [hcheap a ha hsmall w hw]) with
    ⟨a, w, cut, j, rest, before, cb, habove, _, _, he, _, _, hsrc, _⟩ | hcreate
  · have hmem : a ∈ allSrcs pre := by
      rw [he, allSrcs_append, allSrcs]
      exact List.mem_append_right _ (List.mem_append_left _ hsrc)
    rw [allSrcs_append, countGt_append]
    have := countGt_pos hmem habove
    omega
  · obtain ⟨cut, i, rest, before, after, cb, ca, _, hrun, hstep, _, hw, hn⟩ := hcreate
    exact False.elim (hn (linear_mark_source dual hz hadd hstep
      (runOps_preserves_validDeg cut hrun hd) hw))

/-- The interval starts immediately after a putative displacement and ends at
    the rank-loss pivot. Recovery of a separated character in a demanded cheap
    cell at the pivot contributes one read beyond the rank-loss suffix floor. -/
theorem recovery_at_rank_loss
    (p : Program) (S : Nat) (dual : LinVec → Bool) (hz : dual vZero = false)
    (hadd : ∀ x y, dual (vAdd x y) = (dual x ^^ dual y))
    (earlier bridge : List Inst) (i : Inst) (tail : List Inst)
    {m mid next f : Mem} {c cm cn cf target : Nat} {v : Poly}
    (hops : p.ops = earlier ++ (bridge ++ i :: tail))
    (hp : runOps m c bridge = some (mid, cm))
    (hd : ∀ a w, memGet m a = some w → ValidDeg w)
    (hs : stepInst mid cm i = some (next,cn))
    (ht : runOps next cn tail = some (f,cf))
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hfull : ∀ u, InSpan linXorMod (SuffixTrace.pureReads mid (i :: tail)) (unitVec u))
    (hmiss : ∃ u, ¬ InSpan linXorMod (SuffixTrace.pureReads next tail) (unitVec u))
    (htarget : target ∈ demand p.outputs (i :: tail)) (hsmall : target ≤ S)
    (hv : memGet mid target = some v) (hm : dual (lOfPoly v) = true)
    (hcheap : ∀ a ∈ demand p.outputs (bridge ++ i :: tail), a ≤ S →
      ∀ w, memGet m a = some w → dual (lOfPoly w) = false) :
    36 ≤ S + opsReadsAbove S p + exitReadsAbove S p := by
  have hrecovery := separated_recovery_charge dual hz hadd p.outputs S bridge (i :: tail)
    hp hd htarget hsmall hv hm hcheap
  have hpivot := RankLossResult.rank_loss_suffix_reads p S i tail hs ht hcol
    (runOps_preserves_validDeg bridge hp hd) hfull hmiss
  unfold opsReadsAbove
  rw [hops, sumList_ops_eq_countGt_allSrcs, allSrcs_append, countGt_append]
  omega

end Matmul4x4.Proofs.DisplacedDemand
