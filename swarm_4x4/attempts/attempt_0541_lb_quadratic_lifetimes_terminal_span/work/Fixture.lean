import FixtureData
import Matmul4x4.Proofs.StaggeredCut

open Matmul4x4.Spec Matmul4x4.Proofs
open Algebra SpaceTime Pigeonhole TierDecomp DependencyPaths StaggeredCut SuffixTrace CutwidthM1 FourUse
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def inner (col : Fin 4) : Fin 4 := if col.val = 3 then 1 else 0

def portsZero (v : Poly) : Bool :=
  (List.range 36).all fun j => !(selectedForm 0 inner v j)

private theorem ports_zero {v : Poly} (h : portsZero v = true) :
    selectedForm 0 inner v = portSpace.zero := by
  funext j
  by_cases hj : j < 36
  · have hh := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    change selectedForm 0 inner v j = false
    simpa using hh
  · change selectedForm 0 inner v j = false
    simp [selectedForm, show ¬j < 32 by omega, show ¬j-32 < 4 by omega]

def gatesZero (m : Mem) : List Inst → Bool
  | [] => true
  | i :: tail =>
    match stepInst m 0 i with
    | none => false
    | some (next, _) =>
      (if isMulInst i then portsZero ((memGet next (instDst i)).getD []) else true) &&
        gatesZero next tail

private theorem gates_sound (pre : List Inst) (i : Inst) (tail : List Inst)
    {m before after : Mem} {c cb ca : Nat}
    (h : gatesZero m (pre ++ i :: tail) = true)
    (hp : runOps m c pre = some (before, cb))
    (hs : stepInst before cb i = some (after, ca)) :
    MulPorts (selectedForm 0 inner) [] i before after := by
  induction pre generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨_, hz⟩ := stepInst_zero_of_some hs
    intro hi v hv
    simp only [List.nil_append, gatesZero, hz, hi, ite_true, hv,
      Option.getD_some, Bool.and_eq_true] at h
    rw [ports_zero h.1]
    exact inSpan_zero portSpace []
  | cons k pre ih =>
    simp only [runOps] at hp
    cases hk : stepInst m c k with
    | none => simp [hk] at hp
    | some pair =>
      obtain ⟨next, cn⟩ := pair
      rw [hk] at hp
      obtain ⟨_, hz⟩ := stepInst_zero_of_some hk
      simp only [List.cons_append, gatesZero, hz, Bool.and_eq_true] at h
      exact ih h.2 hp

def solo (u : Fin 32) : Poly := [([u.val], 1)]

def seesUnit (u : Fin 32) (m : Mem) : List Inst → Bool
  | [] => false
  | i :: tail =>
    (instSrcs i).any (fun a => decide (memGet m a = some (solo u))) ||
      match stepInst m 0 i with
      | none => false
      | some (next, _) => seesUnit u next tail

private theorem saw_unit {u : Fin 32} {m f : Mem} {c cf : Nat} {ops : List Inst}
    (hr : runOps m c ops = some (f, cf)) (hh : seesUnit u m ops = true) :
    unitVec u ∈ pureReads m ops := by
  induction ops generalizing m c with
  | nil => simp [seesUnit] at hh
  | cons i tail ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some pair =>
      obtain ⟨next, cn⟩ := pair
      rw [hs] at hr
      obtain ⟨_, hz⟩ := stepInst_zero_of_some hs
      rw [pureReads_cons hs]
      simp only [seesUnit, hz, Bool.or_eq_true] at hh
      rcases hh with hc | ht
      · obtain ⟨a, ha, hval⟩ := List.any_eq_true.mp hc
        have hv := of_decide_eq_true hval
        have hq : qOfPoly (solo u) = qZero := by
          apply qOfPoly_eq_zero_of_maxDeg_le_one
          simp [solo, maxDeg]
        have hl : lOfPoly (solo u) = unitVec u := by
          funext j
          change bxor (([u.val] == [j.val]) && intOdd 1) false = (j.val == u.val)
          simp [bxor_false, intOdd, BEq.comm]
        rw [← hl]
        exact List.mem_append_left _ (stepPure_mem ha hv hq)
      · exact List.mem_append_right _ (ih hr ht)

def initial := List.zip staggered.inputs (symbolicInputs 4)
def startState := (runOps initial 0 (staggered.ops.take 27)).getD ([],0)
def post := staggered.ops.drop 27
def endState := (runOps startState.1 startState.2 post).getD ([],0)

private theorem trace_run : runOps startState.1 startState.2 post = some endState := by rfl

theorem staggered_suffix_reads :
    11 ≤ countGt 25 (allSrcs post) + exitReadsAbove 25 staggered := by
  apply selected_reads staggered post 25 0 inner trace_run (by rfl)
  · decide
  · intro u
    apply inSpan_mem linXorMod
    apply saw_unit trace_run
    exact forall_fin_of_all (fun u => seesUnit u startState.1 post) (by decide) u
  · intro pre i tail m₁ m₂ c₁ c₂ he hp hs
    apply gates_sound pre i tail _ hp hs
    rw [← he]
    decide

#print axioms staggered_valid
#print axioms staggered_suffix_reads
theorem no_costly_prefix : countGt 25 (allSrcs (staggered.ops.take 27)) = 0 := by decide
theorem no_costly_heads : countGt 25 (allSrcs (post.take 2)) = 0 := by decide
