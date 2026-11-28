import Matmul4x4.Proofs.CutwidthM1
import Matmul4x4.Proofs.DependencyPaths

namespace Matmul4x4.Proofs.BackwardLinearReads

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.SpaceTime
open Matmul4x4.Proofs.CutwidthM1 Matmul4x4.Proofs.LoomisWhitney

/-- A product carries no linear coefficient, so its ports are irrelevant
    when tracing the linear parts of a prescribed list of later operands. -/
def linearSrcs : Inst → List Nat
  | .mul .. => []
  | i => instSrcs i

def linearDemand (targets : List Nat) : List Inst → List Nat
  | [] => targets
  | i :: rest =>
    let next := linearDemand targets rest
    if instDst i ∈ next then
      linearSrcs i ++ next.filter (· != instDst i)
    else next

private theorem step_span {i : Inst} {m n : Mem} {c d : Nat}
    (hs : stepInst m c i = some (n,d))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (gs : List LinVec)
    (hin : ∀ a ∈ linearSrcs i, ∀ v, memGet m a = some v →
      InSpan linXorMod gs (lOfPoly v))
    {v : Poly} (hv : memGet n (instDst i) = some v) :
    InSpan linXorMod gs (lOfPoly v) := by
  cases i with
  | copy dst s =>
    obtain ⟨x,hx,rfl⟩ := stepInst_copy_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    exact hin s (by simp [linearSrcs, instSrcs]) x hx
  | add dst s t | sub dst s t =>
    obtain ⟨x,y,hx,hy,rfl⟩ := by first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    first | rw [lOfPoly_polyAdd] | rw [lOfPoly_polySub]
    exact inSpan_add linXorMod gs (hin s (by simp [linearSrcs, instSrcs]) x hx)
      (hin t (by simp [linearSrcs, instSrcs]) y hy)
  | mul dst s t =>
    obtain ⟨x,y,z,hx,hy,hm,rfl⟩ := stepInst_mul_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    rw [(polyMulChecked_props (hd s x hx) (hd t y hy) hm).2.1]
    exact inSpan_zero linXorMod gs

/-- Only the cut versions in the backward linear dependency cone can
    contribute to the targeted later coefficients. -/
theorem target_span (ops : List Inst) (targets : List Nat)
    {m f : Mem} {c cf : Nat} (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (gs : List LinVec)
    (hcut : ∀ a ∈ linearDemand targets ops, ∀ v, memGet m a = some v →
      InSpan linXorMod gs (lOfPoly v)) :
    ∀ a ∈ targets, ∀ v, memGet f a = some v →
      InSpan linXorMod gs (lOfPoly v) := by
  induction ops generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact hcut
  | cons i rest ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨n,cn⟩ := state
      simp only [hs] at hr
      apply ih hr (stepInst_preserves_validDeg hd hs)
      intro a ha v hv
      by_cases h : a = instDst i
      · subst a
        apply step_span hs hd gs _ hv
        intro b hb w hw
        exact hcut b (by simp [linearDemand, ha, hb]) w hw
      · rw [stepInst_other_eq hs h] at hv
        apply hcut a _ v hv
        by_cases hw : instDst i ∈ linearDemand targets rest <;>
          simp [linearDemand, hw, ha, h]

def linearReadPorts : List Inst → List Nat
  | [] => []
  | i :: rest => linearSrcs i ++ linearReadPorts rest

/-- Backward cone read occurrences, with multiplicities at each instruction. -/
def demandedLinearPorts (targets : List Nat) : List Inst → List Nat
  | [] => []
  | i :: rest =>
    let tail := demandedLinearPorts targets rest
    if instDst i ∈ linearDemand targets rest then linearSrcs i ++ tail else tail

theorem demandedLinearPorts_le (S : Nat) (targets : List Nat) (ops : List Inst) :
    countGt S (demandedLinearPorts targets ops) ≤ countGt S (linearReadPorts ops) := by
  induction ops with
  | nil => exact Nat.le_refl _
  | cons i rest ih =>
    simp only [demandedLinearPorts, linearReadPorts, countGt_append]
    split
    · rw [countGt_append]
      omega
    · omega

/-- A demanded cut address either persists to a target or is read within its
    linear dependency cone. -/
theorem linearDemand_sub (ops : List Inst) (targets : List Nat) :
    linearDemand targets ops ⊆ demandedLinearPorts targets ops ++ targets := by
  induction ops with
  | nil => intro a ha; simpa [linearDemand, demandedLinearPorts] using ha
  | cons i rest ih =>
    intro a ha
    by_cases h : instDst i ∈ linearDemand targets rest
    · simp only [linearDemand, demandedLinearPorts, h, ite_true] at ha ⊢
      rcases List.mem_append.mp ha with hs | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hs)
      · simpa only [List.append_assoc] using
          List.mem_append_right (linearSrcs i) (ih (List.mem_filter.mp hs).1)
    · simp only [linearDemand, demandedLinearPorts, h, ite_false] at ha ⊢
      exact ih ha

/-- Trace the demanded cut version to a source port with no prior overwrite.
    The destination of that very instruction can be the source address. -/
theorem linearDemand_cut_read (ops : List Inst) (targets : List Nat) {a : Nat}
    (ha : a ∈ linearDemand targets ops) :
    (∃ pre i rest, ops = pre ++ i :: rest ∧ a ∉ pre.map instDst ∧
      instDst i ∈ linearDemand targets rest ∧ a ∈ linearSrcs i) ∨
    (a ∈ targets ∧ a ∉ ops.map instDst) := by
  induction ops with
  | nil => exact Or.inr ⟨ha, by simp⟩
  | cons i rest ih =>
    have hor : (instDst i ∈ linearDemand targets rest ∧ a ∈ linearSrcs i) ∨
        (a ≠ instDst i ∧ a ∈ linearDemand targets rest) := by
      by_cases h : instDst i ∈ linearDemand targets rest
      · simpa [linearDemand, h, and_comm] using ha
      · have ha' : a ∈ linearDemand targets rest := by simpa [linearDemand, h] using ha
        exact Or.inr ⟨fun he => h (he ▸ ha'), ha'⟩
    rcases hor with ⟨hi, hs⟩ | ⟨hne, ht⟩
    · exact Or.inl ⟨[],i,rest,rfl,by simp,hi,hs⟩
    · rcases ih ht with ⟨pre,j,tail,he,hw,hj,hsrc⟩ | ⟨hout, hw⟩
      · exact Or.inl ⟨i :: pre,j,tail,by simp [he],by simp [hne,hw],hj,hsrc⟩
      · exact Or.inr ⟨hout,by simp [hne,hw]⟩

noncomputable def expensiveCut (S : Nat) (targets : List Nat) (ops : List Inst) : List Nat :=
  (dedupNat (linearDemand targets ops)).filter (fun a => S < a)

/-- Each expensive cut version requires at least one expensive operand read
    before recovery. The count uses distinct physical cut addresses. -/
theorem expensiveCut_le (S : Nat) (targets : List Nat) (ops : List Inst)
    (hcheap : ∀ a ∈ targets, a ≤ S) :
    (expensiveCut S targets ops).length ≤ countGt S (demandedLinearPorts targets ops) := by
  have h : (expensiveCut S targets ops).length ≤
      ((demandedLinearPorts targets ops).filter (fun a => S < a)).length := by
    apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _))
    intro a ha
    have ⟨hd, hs⟩ := List.mem_filter.mp ha
    have hgt : S < a := of_decide_eq_true hs
    rcases List.mem_append.mp (linearDemand_sub ops targets ((mem_dedupNat _).mp hd)) with h | h
    · exact List.mem_filter.mpr ⟨h, hs⟩
    · exact False.elim (by have := hcheap a h; omega)
  have eq (xs : List Nat) : (xs.filter (fun a => S < a)).length = countGt S xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : S < x <;> simp [List.filter, countGt, sumList_cons, hx, b2n, ih, Nat.add_comm]
  rwa [eq] at h

open Matmul4x4.Proofs.DependencyPaths

private theorem projected_comb (ev : Nat → LinVec → Bool)
    (hz : ∀ j, ev j vZero = false)
    (hadd : ∀ j x y, ev j (vAdd x y) = bxor (ev j x) (ev j y))
    (gs : List LinVec) (ps : List (Nat → Bool))
    (hg : ∀ x ∈ gs, InSpan portSpace ps (fun j => ev j x))
    (k : Nat) : InSpan portSpace ps (fun j => ev j (comb linXorMod gs k)) := by
  induction gs generalizing k with
  | nil =>
    have hzero : (fun j => ev j (comb linXorMod [] k)) = portSpace.zero := by
      funext j; exact hz j
    rw [hzero]
    exact inSpan_zero portSpace ps
  | cons x xs ih =>
    have htail := ih (fun y hy => hg y (List.Mem.tail _ hy)) (k / 2)
    unfold comb
    split
    · have he : (fun j => ev j (linXorMod.add x (comb linXorMod xs (k / 2)))) =
          portSpace.add (fun j => ev j x) (fun j => ev j (comb linXorMod xs (k / 2))) := by
        funext j; exact hadd j _ _
      rw [he]
      exact inSpan_add portSpace ps (hg x (List.Mem.head _)) htail
    · exact htail

/-- Recovery rank is bounded by any source cover of demanded versions whose
    linear parts may lie outside the cheap span. -/
theorem recovery_rank_le_of_cover (ops : List Inst) (targets sources : List Nat)
    {m f : Mem} {c cf : Nat} (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (cheap vs : List LinVec) (ev : Nat → LinVec → Bool)
    (hz : ∀ j, ev j vZero = false)
    (hadd : ∀ j x y, ev j (vAdd x y) = bxor (ev j x) (ev j y))
    (hkill : ∀ j x, x ∈ cheap → ev j x = false)
    (hpiv : ∀ i j, i < vs.length → j < vs.length →
      ev j (nthDef vZero vs i) = (i == j))
    (hcut : ∀ a ∈ linearDemand targets ops, a ∉ sources →
      ∀ v, memGet m a = some v → InSpan linXorMod cheap (lOfPoly v))
    (hvs : ∀ x ∈ vs, ∃ a ∈ targets, ∃ v, memGet f a = some v ∧ lOfPoly v = x) :
    vs.length ≤ sources.length := by
  let high := myFilterMap (fun a => (memGet m a).map lOfPoly) sources
  have hspan : ∀ x ∈ vs, InSpan linXorMod (cheap ++ high) x := by
    intro x hx
    obtain ⟨a,ha,v,hv,rfl⟩ := hvs x hx
    apply target_span ops targets hr hd _ _ a ha v hv
    intro b hb w hw
    by_cases hs : b ∉ sources
    · exact inSpan_mono linXorMod cheap
        (fun y hy => inSpan_mem linXorMod _ (List.mem_append_left _ hy)) (hcut b hb hs w hw)
    · apply inSpan_mem linXorMod _
      apply List.mem_append_right
      apply mem_myFilterMap_of _
      · exact Classical.not_not.mp hs
      · simp [hw]
  let project : LinVec → Nat → Bool := fun x j => ev j x
  have hp : ∀ x ∈ vs, InSpan portSpace (high.map project) (project x) := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := hspan x hx
    apply projected_comb ev hz hadd
    intro y hy
    rcases List.mem_append.mp hy with hc | hh
    · have hzero : (fun j => ev j y) = portSpace.zero := by
        funext j; exact hkill j y hc
      rw [hzero]
      exact inSpan_zero portSpace _
    · exact inSpan_mem portSpace _ (List.mem_map_of_mem hh)
  have hdim := pivots_le_length portSpace (high.map project) (vs.map project)
    (fun j w => w j) (fun _ => rfl) (fun _ _ _ => rfl) (by
      intro i j hi hj
      simp only [List.length_map] at hi hj
      rw [nthDef_map_lw vZero portSpace.zero project vs i hi]
      exact hpiv i j hi hj) (by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        exact hp y hy)
  simp only [List.length_map] at hdim
  exact Nat.le_trans hdim (myFilterMap_len_le _ _)

/-- Independent recovered linear directions, modulo the cheap cut span,
    each require a distinct expensive cut source. The targets can be the
    cheap ports of the last output-demanded consumers of displaced values. -/
theorem recovery_rank_le (S : Nat) (ops : List Inst) (targets : List Nat)
    {m f : Mem} {c cf : Nat} (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (cheap vs : List LinVec) (ev : Nat → LinVec → Bool)
    (hz : ∀ j, ev j vZero = false)
    (hadd : ∀ j x y, ev j (vAdd x y) = bxor (ev j x) (ev j y))
    (hkill : ∀ j x, x ∈ cheap → ev j x = false)
    (hpiv : ∀ i j, i < vs.length → j < vs.length →
      ev j (nthDef vZero vs i) = (i == j))
    (hcut : ∀ a ∈ linearDemand targets ops, a ≤ S →
      ∀ v, memGet m a = some v → InSpan linXorMod cheap (lOfPoly v))
    (hvs : ∀ x ∈ vs, ∃ a ∈ targets, ∃ v, memGet f a = some v ∧ lOfPoly v = x) :
    vs.length ≤ (expensiveCut S targets ops).length := by
  apply recovery_rank_le_of_cover ops targets (expensiveCut S targets ops) hr hd cheap vs ev
    hz hadd hkill hpiv _ hvs
  intro a ha hs v hv
  by_cases h : a ≤ S
  · exact hcut a ha h v hv
  · exact False.elim
      (hs (List.mem_filter.mpr ⟨(mem_dedupNat _).mpr ha, decide_eq_true (by omega)⟩))

/-- A high multiplication port cannot pay for recovery of a lost linear
    direction. Only distinct expensive nonmultiplication cut sources count. -/
theorem recovery_rank_charge (S : Nat) (ops : List Inst) (targets : List Nat)
    {m f : Mem} {c cf : Nat} (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hcheap : ∀ a ∈ targets, a ≤ S)
    (cheap vs : List LinVec) (ev : Nat → LinVec → Bool)
    (hz : ∀ j, ev j vZero = false)
    (hadd : ∀ j x y, ev j (vAdd x y) = bxor (ev j x) (ev j y))
    (hkill : ∀ j x, x ∈ cheap → ev j x = false)
    (hpiv : ∀ i j, i < vs.length → j < vs.length →
      ev j (nthDef vZero vs i) = (i == j))
    (hcut : ∀ a ∈ linearDemand targets ops, a ≤ S →
      ∀ v, memGet m a = some v → InSpan linXorMod cheap (lOfPoly v))
    (hvs : ∀ x ∈ vs, ∃ a ∈ targets, ∃ v, memGet f a = some v ∧ lOfPoly v = x) :
    vs.length ≤ countGt S (demandedLinearPorts targets ops) :=
  Nat.le_trans (recovery_rank_le S ops targets hr hd cheap vs ev hz hadd hkill hpiv hcut hvs)
    (expensiveCut_le S targets ops hcheap)

end Matmul4x4.Proofs.BackwardLinearReads
