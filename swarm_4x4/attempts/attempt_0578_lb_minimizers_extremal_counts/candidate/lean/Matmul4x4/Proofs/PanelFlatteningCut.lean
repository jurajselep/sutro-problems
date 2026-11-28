import Matmul4x4.Proofs.CutProductSplit
import Matmul4x4.Proofs.OppositePanelDeadline
import Matmul4x4.Proofs.UnopenedFlattening

namespace Matmul4x4.Proofs.PanelFlatteningCut

open Matmul4x4.Spec Algebra CutwidthM1 FourUse Pigeonhole SpaceTime SuffixTrace TierDecomp
open UnopenedFlattening OppositePanelDeadline

/-- The mask tests whether a coordinate's original address has yet been read. -/
def unopened (p : Program) (pre : List Inst) : LinVec :=
  fun u => decide (nthDef 0 p.inputs u.val ∉ allSrcs pre)

def suffixQuota (p : Program) (pre post : List Inst) (m : Mem) : Prop :=
  let U := unopened p pre
  let products := untagged (collectEssMulWedgesExact m post p.outputs)
  (partnerRows U).length ≤ touching U products + double U products

private theorem prefix_reads_quiet (p : Program) (hlen : p.inputs.length = 32)
    {pre : List Inst} {m : Mem} {c : Nat}
    (run : runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c))
    (x : LinVec) (hx : x ∈ pureReads (p.inputs.zip (symbolicInputs 4)) pre)
    (u : Fin 32) (hu : unopened p pre u = true) : x u = false := by
  obtain ⟨earlier, i, later, mid, cm, a, v, split, hr, ha, hv, _, rfl⟩ :=
    reads_source run hx
  have quiet : nthDef 0 p.inputs u.val ∉ allSrcs pre := of_decide_eq_true hu
  have source : a ∈ allSrcs pre := by
    rw [split, allSrcs_append]
    exact List.mem_append_right _ (by simp [allSrcs, ha])
  have quietEarlier : nthDef 0 p.inputs u.val ∉ allSrcs earlier := by
    intro h
    apply quiet
    rw [split, allSrcs_append]
    exact List.mem_append_left _ h
  have isolated := noVar_ops1_trace u (nthDef 0 p.inputs u.val) earlier quietEarlier hr
    (fun a v hv => (initMem_validDeg_and_qZero p.inputs a v hv).1)
    (fun _ hne _ hv => noVar_initMem_ne hlen u hne hv)
  exact (isolated.1 a (fun he => quiet (he ▸ source)) v hv).1

private theorem restrict_of_quiet (U x : LinVec)
    (quiet : ∀ u, U u = true → x u = false) : restrict U x = vZero := by
  funext u
  cases hu : U u with
  | false => simp [restrict, vZero, hu]
  | true => simp [restrict, vZero, hu, quiet u hu]

private theorem no_generators (U : LinVec) (ws : List (LinVec × LinVec))
    (quiet : ∀ w ∈ ws, restrict U w.1 = vZero ∧ restrict U w.2 = vZero) :
    (untagged ws).flatMap (generators U) = [] := by
  refine (List.flatMap_eq_nil_iff (l := untagged ws) (f := generators U)).2 ?_
  intro x hx
  change x ∈ ws.map (fun w => ⟨w.1,w.2,fun _ => true⟩) at hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  have ⟨hleft,hright⟩ := quiet w hw
  unfold generators
  rw [if_pos hleft, if_pos hright]

/-- Prefix products contribute zero to the flattening for the physical
unopened-input mask. The remaining budget counts exact post occurrences. -/
theorem flattening_at_cut (p : Program) (hv : ValidMatmul4x4 p)
    (pre post : List Inst) (split : p.ops = pre ++ post)
    {m : Mem} {c : Nat}
    (run : runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c)) :
    suffixQuota p pre post m := by
  obtain ⟨hlen, _, _, _, _, _, _⟩ := unpack_valid p hv
  obtain ⟨front, eq, _, pure⟩ := CutProductSplit.exact_split pre post p.outputs run
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  let U := unopened p pre
  have hhead := no_generators U front (fun w hw => ⟨
    restrict_of_quiet U w.1 (prefix_reads_quiet p hlen run _ (pure w hw).1),
    restrict_of_quiet U w.2 (prefix_reads_quiet p hlen run _ (pure w hw).2)⟩)
  have quota := program_quota p hv U
  simp only at quota
  rw [split, eq, ← total_length] at quota
  simp only [untagged, List.map_append, List.flatMap_append] at quota
  change (partnerRows U).length ≤
    ((untagged front).flatMap (generators U) ++
      (untagged (collectEssMulWedgesExact m post p.outputs)).flatMap (generators U)).length at quota
  rw [hhead, List.nil_append, total_length] at quota
  exact quota

/-- The panel deadline and the two flattening quotas use the same
last full pure-read post, pivot, and original addresses. -/
theorem joint_boundary (p : Program) (hv : ValidMatmul4x4 p)
    (budget : opsReadsAbove 16 p + exitReadsAbove 16 p ≤ 20) :
    ∃ pre pivot tail m c next c', ∃ dual : LinVec → Bool,
      p.ops = pre ++ pivot :: tail ∧
      runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c pivot = some (next,c') ∧
      (∀ x, InSpan linXorMod (pureReads m (pivot :: tail)) (unitVec x)) ∧
      (∃ u, dual (unitVec u) = true) ∧
      (∀ x ∈ pureReads next tail, dual x = false) ∧
      (¬ ∀ k, ∃ i, dual (unitVec (left i k)) = true) ∧
      (¬ ∀ k, ∃ j, dual (unitVec (right k j)) = true) ∧
      (∀ u, dual (unitVec u) = true → unopened p (pre ++ [pivot]) u = false) ∧
      (∀ i k, dual (unitVec (left i k)) = true →
        ∀ j, unopened p (pre ++ [pivot]) (right k j) = false) ∧
      (∀ k j, dual (unitVec (right k j)) = true →
        ∀ i, unopened p (pre ++ [pivot]) (left i k) = false) ∧
      suffixQuota p pre (pivot :: tail) m ∧
      suffixQuota p (pre ++ [pivot]) tail next := by
  obtain ⟨pre,pivot,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hcol,hfull,u,hu⟩ :=
    RankLossBoundary.boundary p hv
  obtain ⟨dual,hz,hadd,hkill,hunit⟩ := SuffixSeparator.separate_unit _ u hu
  have nonzero : ∃ x, dual (unitVec x) = true := ⟨u,hunit⟩
  obtain ⟨narrowLeft,narrowRight⟩ :=
    narrow_at_cut p hv budget pre tail pivot hp hr hs ht hcol hfull dual hz hadd hkill nonzero
  have split : p.ops = (pre ++ [pivot]) ++ tail := by simpa [List.append_assoc] using hp
  obtain ⟨_,_,_,f',cf',whole,_⟩ := unpack_valid p hv
  rw [split] at whole
  obtain ⟨mid,cm,run,_⟩ := LoomisWhitney.runOps_append (pre ++ [pivot]) tail whole
  obtain ⟨mid',cm',run',one⟩ := LoomisWhitney.runOps_append pre [pivot] run
  rw [hr, Option.some.injEq, Prod.mk.injEq] at run'
  obtain ⟨rfl,rfl⟩ := run'
  simp only [runOps,hs,Option.some.injEq,Prod.mk.injEq] at one
  obtain ⟨rfl,rfl⟩ := one
  obtain ⟨leftPanel,rightPanel⟩ :=
    opposite_panels dual hz hadd p hv _ _ split run hkill
  refine ⟨pre,pivot,tail,m,c,next,c',dual,hp,hr,hs,hfull,nonzero,hkill,
    narrowLeft,narrowRight,?_,?_,?_,flattening_at_cut p hv _ _ hp hr,
    flattening_at_cut p hv _ _ split run⟩
  · intro u odd
    simp [unopened, own_support dual p hv _ _ split run hkill u odd]
  · intro i k odd j
    simp [unopened, leftPanel i k odd j]
  · intro k j odd i
    simp [unopened, rightPanel k j odd i]

end Matmul4x4.Proofs.PanelFlatteningCut
