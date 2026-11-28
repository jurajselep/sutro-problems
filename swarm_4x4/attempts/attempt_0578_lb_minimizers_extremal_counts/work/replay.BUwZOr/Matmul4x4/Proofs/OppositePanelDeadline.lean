import Matmul4x4.Proofs.RankLossGates
import Matmul4x4.Proofs.RankLossResult

namespace Matmul4x4.Proofs.OppositePanelDeadline

open Matmul4x4.Spec Algebra CutwidthM1 DependencyPaths FourUse LoomisWhitney
open Pigeonhole RankLossGates SpaceTime SuffixTrace TierDecomp

private def column (dual : LinVec → Bool) (u : Fin 32) (v : Poly) : Nat → Bool :=
  fun _ => dual (iota (qOfPoly v) u)

private theorem scaled_output_zero (dual : LinVec → Bool) (u : Fin 32)
    (zero : dual vZero = false)
    (add : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (p : Program) (hv : ValidMatmul4x4 p) (past tail : List Inst)
    (split : p.ops = past ++ tail)
    {m : Mem} {c : Nat}
    (run : runOps (p.inputs.zip (symbolicInputs 4)) 0 past = some (m,c))
    (kill : ∀ x ∈ pureReads m tail, dual x = false)
    (quiet : nthDef 0 p.inputs u.val ∉ allSrcs past) :
    ∀ i j, dual (iota (cOut i j) u) = false := by
  obtain ⟨len, _, _, f, cf, allRun, collect⟩ := unpack_valid p hv
  rw [split] at allRun
  obtain ⟨mid, cm, midRun, tailRun⟩ := runOps_append past tail allRun
  rw [run, Option.some.injEq, Prod.mk.injEq] at midRun
  obtain ⟨rfl,rfl⟩ := midRun
  have initial a v h := (initMem_validDeg_and_qZero p.inputs a v h).1
  have validPast := runOps_preserves_validDeg past run initial
  have unread : u ∈ unreadIdxs p.inputs past := by
    classical
    simp [unreadIdxs, mem_finList, quiet]
  obtain ⟨unwritten, _, isolated⟩ := unread_isolation_at_tau p past tail len run tailRun collect unread
  have cleanPast (a : Nat) (v : Poly) (h : memGet m a = some v) :
      iota (qOfPoly v) u = vZero := by
    by_cases eq : a = nthDef 0 p.inputs u.val
    · subst a
      rw [runOps_not_dst_eq past run unwritten] at h
      rw [(initMem_validDeg_and_qZero p.inputs _ _ h).2]
      rfl
    · funext x
      exact (isolated a eq v h).2 x
  have hAdd (x y : Poly) :
      column dual u (polyAdd x y) = portSpace.add (column dual u x) (column dual u y) := by
    funext j
    rw [column, qOfPoly_polyAdd]; exact add (iota (qOfPoly x) u) (iota (qOfPoly y) u)
  have hSub (x y : Poly) :
      column dual u (polySub x y) = portSpace.add (column dual u x) (column dual u y) := by
    funext j
    rw [column, qOfPoly_polySub]; exact add (iota (qOfPoly x) u) (iota (qOfPoly y) u)
  obtain ⟨final, _⟩ := replay_ports (column dual u) hAdd hSub [] [] (fun _ h => h)
    tail p.outputs tailRun (by
      intro prev inst rest m₁ m₂ c₁ c₂ he hp hs hmul v hv'
      cases inst with
      | mul d s t =>
        have hvalid := runOps_preserves_validDeg prev hp validPast
        have projects := product_projects_zero dual (fun _ => u) zero add hvalid hs
          (fun a w ha hw hq => kill _ (he ▸ read_mem prev rest hp hs ha hw hq)) hv'
        have observed := congrFun projects 32
        have eq : column dual u v = portSpace.zero := by
          funext j
          simpa [rankLossProjection, column, portSpace] using observed
        rw [eq]
        exact inSpan_zero portSpace []
      | copy | add | sub => contradiction) (by
      intro a _ v hv'
      have eq : column dual u v = portSpace.zero := by
        funext j
        exact (congrArg dual (cleanPast a v hv')).trans zero
      rw [eq]
      exact inSpan_zero portSpace [])
  intro i j
  obtain ⟨lenOut, _, atIndex⟩ := collectOutputs_props p.outputs collect
  rw [expectedMatmulOutputs4_len] at lenOut
  let idx := 4 * i.val + j.val
  have lt : idx < p.outputs.length := by rw [lenOut]; dsimp [idx]; omega
  obtain ⟨mask, _, hm⟩ := final _ (nthDef_mem 0 p.outputs idx lt) _ (atIndex idx lt)
  have observed := congrFun hm.symm 0
  simpa only [column, comb, idx, qOfPoly_expected, portSpace] using observed

private theorem split_first_source (a : Nat) (ops : List Inst)
    (hasRead : a ∈ allSrcs ops) :
    ∃ before inst after, ops = before ++ inst :: after ∧
      a ∉ allSrcs before ∧ a ∈ instSrcs inst := by
  induction ops with
  | nil => simp [allSrcs] at hasRead
  | cons inst rest ih =>
    by_cases atHead : a ∈ instSrcs inst
    · exact ⟨[], inst, rest, rfl, by simp [allSrcs], atHead⟩
    · simp only [allSrcs, List.mem_append] at hasRead
      obtain ⟨before, next, after, eq, quiet, reads⟩ := ih (hasRead.resolve_left atHead)
      exact ⟨inst :: before, next, after, by simp [eq], by simp [allSrcs, atHead, quiet], reads⟩

/-- A separator also requires its own support to have been read through the
cut. The original of any unread coordinate would otherwise supply its unit
as a pure operand of the suffix. -/
theorem own_support (dual : LinVec → Bool)
    (p : Program) (hv : ValidMatmul4x4 p) (past tail : List Inst)
    (split : p.ops = past ++ tail)
    {m : Mem} {c : Nat}
    (run : runOps (p.inputs.zip (symbolicInputs 4)) 0 past = some (m,c))
    (kill : ∀ x ∈ pureReads m tail, dual x = false)
    (u : Fin 32) (odd : dual (unitVec u) = true) :
    nthDef 0 p.inputs u.val ∈ allSrcs past := by
  classical
  apply Classical.byContradiction
  intro quiet
  obtain ⟨len, _, nodup, f, cf, allRun, collect⟩ := unpack_valid p hv
  let home := nthDef 0 p.inputs u.val
  have allRead : home ∈ allSrcs p.ops := by
    by_cases hn : home ∈ allSrcs p.ops
    · exact hn
    · have unread : u ∈ unreadIdxs p.inputs p.ops := by
        simp [unreadIdxs, mem_finList, show nthDef 0 p.inputs u.val ∉ allSrcs p.ops from hn]
      have empty := unreadIdxs_full_len_zero p len allRun collect
      simp [List.length_eq_zero_iff.mp empty] at unread
  rw [split, allSrcs_append] at allRead
  obtain ⟨before, inst, after, eq, quietBefore, reads⟩ :=
    split_first_source home tail ((List.mem_append.mp allRead).resolve_left quiet)
  have allSplit : p.ops = (past ++ before) ++ inst :: after := by simp [split, eq, List.append_assoc]
  rw [allSplit] at allRun
  obtain ⟨m₁, c₁, pastRun, restRun⟩ := runOps_append (past ++ before) (inst :: after) allRun
  obtain ⟨mid, cm, cutRun, beforeRun⟩ := runOps_append past before pastRun
  rw [run, Option.some.injEq, Prod.mk.injEq] at cutRun
  obtain ⟨rfl, rfl⟩ := cutRun
  have unread : u ∈ unreadIdxs p.inputs (past ++ before) := by
    simp [unreadIdxs, mem_finList, allSrcs_append, quiet, show
      nthDef 0 p.inputs u.val ∉ allSrcs before from quietBefore]
  obtain ⟨unwritten, _, _⟩ :=
    unread_isolation_at_tau p (past ++ before) (inst :: after) len pastRun restRun collect unread
  obtain ⟨v, original⟩ := memGet_zip_of_mem_keys
    (by rw [len]; rfl : p.inputs.length = (symbolicInputs 4).length)
    (nthDef_mem 0 p.inputs u.val (by rw [len]; exact u.isLt))
  obtain ⟨idx, hidx, addr, val⟩ := memGet_zip_index
    (by rw [len]; rfl : p.inputs.length = (symbolicInputs 4).length) original
  have indexEq : idx = u.val :=
    nthDef_inj_of_noDup 0 p.inputs nodup idx u.val hidx (by rw [len]; exact u.isLt) addr
  have lin : lOfPoly v = unitVec u := by
    funext x
    rw [← val, lOfPoly_symbolicInputs4 (by omega), indexEq]
    by_cases eq : u = x
    · subst x; simp [unitVec]
    · have ne : u.val ≠ x.val := fun h => eq (Fin.ext h)
      simp [unitVec, beq_false_of_ne ne, beq_false_of_ne (Ne.symm eq)]
  have atRead : memGet m₁ home = some v := by
    rw [runOps_not_dst_eq (past ++ before) pastRun unwritten]
    exact original
  simp only [runOps] at restRun
  cases step : stepInst m₁ c₁ inst with
  | none => simp [step] at restRun
  | some next =>
    obtain ⟨m₂,c₂⟩ := next
    have pure := (initMem_validDeg_and_qZero p.inputs _ _ original).2
    have sees := kill _ (eq ▸ read_mem before after beforeRun step reads atRead pure)
    rw [lin, odd] at sees
    contradiction

def left (i k : Fin 4) : Fin 32 := ⟨4*i.val+k.val, by omega⟩
def right (k j : Fin 4) : Fin 32 := ⟨16+4*k.val+j.val, by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem right_column :
    ∀ i k j : Fin 4, ∀ x : Fin 32, cOut i j (right k j) x = unitVec (left i k) x := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem left_column :
    ∀ i k j : Fin 4, ∀ x : Fin 32, cOut i j (left i k) x = unitVec (right k j) x := by
  decide

/-- In a valid program, once the pure reads of the remaining suffix all
annihilate a dual, a nonzero unit of that dual forces every input address of
the opposite inner-index panel to have been read in the prefix. The prefix
may include the rank-loss multiplication. -/
theorem opposite_panels (dual : LinVec → Bool)
    (zero : dual vZero = false)
    (add : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (p : Program) (hv : ValidMatmul4x4 p) (past tail : List Inst)
    (split : p.ops = past ++ tail)
    {m : Mem} {c : Nat}
    (run : runOps (p.inputs.zip (symbolicInputs 4)) 0 past = some (m,c))
    (kill : ∀ x ∈ pureReads m tail, dual x = false) :
    (∀ i k, dual (unitVec (left i k)) = true →
      ∀ j, nthDef 0 p.inputs (right k j).val ∈ allSrcs past) ∧
    (∀ k j, dual (unitVec (right k j)) = true →
      ∀ i, nthDef 0 p.inputs (left i k).val ∈ allSrcs past) := by
  classical
  constructor
  · intro i k odd j
    apply Classical.byContradiction; intro quiet
    have dead := scaled_output_zero dual (right k j) zero add p hv past tail split run kill quiet i j
    change dual (fun x => cOut i j (right k j) x) = false at dead
    simp only [right_column, odd] at dead
    contradiction
  · intro k j odd i
    apply Classical.byContradiction; intro quiet
    have dead := scaled_output_zero dual (left i k) zero add p hv past tail split run kill quiet i j
    change dual (fun x => cOut i j (left i k) x) = false at dead
    simp only [left_column, odd] at dead
    contradiction

private theorem map_nodup {α β : Type} (f : α → β)
    (inj : ∀ x y, f x = f y → x = y) :
    ∀ (xs : List α), NoDup xs → NoDup (xs.map f)
  | [], _ => trivial
  | x :: xs, ⟨fresh, distinct⟩ => ⟨fun h => by
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp h
      exact fresh (inj y x eq ▸ hy),
    map_nodup f inj xs distinct⟩

private theorem distinct_inputs_charge {n : Nat} (S : Nat)
    (p : Program) (hv : ValidMatmul4x4 p) (past : List Inst)
    {m : Mem} {c : Nat}
    (run : runOps (p.inputs.zip (symbolicInputs 4)) 0 past = some (m,c))
    (coords : Fin n → Fin 32) (inj : ∀ x y, coords x = coords y → x = y)
    (all : ∀ x, nthDef 0 p.inputs (coords x).val ∈ allSrcs past) :
    n - S ≤ countGt S (allSrcs past) := by
  obtain ⟨len, _, nodup, _⟩ := unpack_valid p hv
  let indices := (finList n).map coords
  let reads := indices.map fun u => nthDef 0 p.inputs u.val
  have lenReads : reads.length = n := by simp [reads, indices, length_finList]
  have unique : NoDup reads :=
    noDup_map_inputs len nodup _ (map_nodup coords inj _ (noDup_finList n))
  let seen := dedupNat (allSrcs past)
  have incl : ∀ a ∈ reads, a ∈ seen := by
    intro a ha
    obtain ⟨coord, hcoord, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hcoord
    exact (mem_dedupNat _).mpr (all i)
  have lengthLE := noDup_sublist_le 0 unique incl
  have pos : ∀ a ∈ seen, a ≥ 1 := fun a h =>
    allSrcs_pos_of_runOps past run a ((mem_dedupNat _).mp h)
  have charge := countGt_ge_sub S seen pos (noDup_dedupNat _)
  exact Nat.le_trans (by omega : n - S ≤ countGt S seen) (countGt_dedupNat_le S _)

/-- A separator meeting all four inner indices on the left forces at least
twenty distinct input reads through the cut: sixteen on the right and
one on the left at each inner index. -/
theorem full_left_width (dual : LinVec → Bool)
    (zero : dual vZero = false)
    (add : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (p : Program) (hv : ValidMatmul4x4 p) (past tail : List Inst)
    (split : p.ops = past ++ tail)
    {m : Mem} {c : Nat}
    (run : runOps (p.inputs.zip (symbolicInputs 4)) 0 past = some (m,c))
    (kill : ∀ x ∈ pureReads m tail, dual x = false)
    (row : Fin 4 → Fin 4)
    (meets : ∀ k, dual (unitVec (left (row k) k)) = true) :
    4 ≤ countGt 16 (allSrcs past) := by
  let kOf (x : Fin 20) (h : ¬x.val < 16) : Fin 4 := ⟨x.val - 16, by omega⟩
  let coords (x : Fin 20) : Fin 32 :=
    if h : x.val < 16 then right ⟨x.val / 4, by omega⟩ ⟨x.val % 4, by omega⟩
    else left (row (kOf x h)) (kOf x h)
  refine distinct_inputs_charge 16 p hv past run coords ?_ ?_
  · intro x y he
    apply Fin.ext
    have values := congrArg Fin.val he
    by_cases hx : x.val < 16 <;> by_cases hy : y.val < 16
    · have ex : (coords x).val = 16 + x.val := by simp [coords, hx, right]; omega
      have ey : (coords y).val = 16 + y.val := by simp [coords, hy, right]; omega
      omega
    · have ex : (coords x).val ≥ 16 := by simp [coords, hx, right]; omega
      have ey : (coords y).val < 16 := by
        unfold coords
        rw [dite_eq_right hy]
        simp only [left, kOf]
        omega
      omega
    · have ex : (coords x).val < 16 := by
        unfold coords
        rw [dite_eq_right hx]
        simp only [left, kOf]
        omega
      have ey : (coords y).val ≥ 16 := by simp [coords, hy, right]; omega
      omega
    · have ex : (coords x).val % 4 = x.val - 16 := by
        unfold coords
        rw [dite_eq_right hx]
        simp only [left, kOf]
        omega
      have ey : (coords y).val % 4 = y.val - 16 := by
        unfold coords
        rw [dite_eq_right hy]
        simp only [left, kOf]
        omega
      omega
  · intro x
    unfold coords
    split
    · rename_i h
      let k : Fin 4 := ⟨x.val / 4, by omega⟩
      exact (opposite_panels dual zero add p hv past tail split run kill).1 (row k) k
        (meets k) ⟨x.val % 4, by omega⟩
    · rename_i h
      exact own_support dual p hv past tail split run kill _ (meets (kOf x h))

/-- The right-side width has the same above-16 charge. -/
theorem full_right_width (dual : LinVec → Bool)
    (zero : dual vZero = false)
    (add : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (p : Program) (hv : ValidMatmul4x4 p) (past tail : List Inst)
    (split : p.ops = past ++ tail)
    {m : Mem} {c : Nat}
    (run : runOps (p.inputs.zip (symbolicInputs 4)) 0 past = some (m,c))
    (kill : ∀ x ∈ pureReads m tail, dual x = false)
    (col : Fin 4 → Fin 4)
    (meets : ∀ k, dual (unitVec (right k (col k))) = true) :
    4 ≤ countGt 16 (allSrcs past) := by
  let kOf (x : Fin 20) (h : ¬x.val < 16) : Fin 4 := ⟨x.val - 16, by omega⟩
  let coords (x : Fin 20) : Fin 32 :=
    if h : x.val < 16 then left ⟨x.val / 4, by omega⟩ ⟨x.val % 4, by omega⟩
    else right (kOf x h) (col (kOf x h))
  have small (x : Fin 20) (h : x.val < 16) : (coords x).val = x.val := by
    simp [coords, h, left]
    omega
  have large (x : Fin 20) (h : ¬x.val < 16) : (coords x).val / 4 = x.val - 12 := by
    unfold coords
    rw [dite_eq_right h]
    simp only [right, kOf]
    have := (col (kOf x h)).isLt
    omega
  refine distinct_inputs_charge 16 p hv past run coords ?_ ?_
  · intro x y he
    apply Fin.ext
    have values := congrArg Fin.val he
    by_cases hx : x.val < 16 <;> by_cases hy : y.val < 16
    · rw [small x hx, small y hy] at values
      exact values
    · have e := large y hy
      rw [← values, small x hx] at e
      omega
    · have e := large x hx
      rw [values, small y hy] at e
      omega
    · have ex := large x hx
      have ey := large y hy
      rw [values] at ex
      omega
  · intro x
    unfold coords
    split
    · rename_i h
      let k : Fin 4 := ⟨x.val % 4, by omega⟩
      exact (opposite_panels dual zero add p hv past tail split run kill).2 k (col k)
        (meets k) ⟨x.val / 4, by omega⟩
    · rename_i h
      exact own_support dual p hv past tail split run kill _ (meets (kOf x h))

/-- At the same rank-loss cut used for the read bound, a budget of
twenty reads above address sixteen rules out full inner width on either
side. This uses the suffix bound before the pivot and charges up to two
additional prefix reads at the pivot. -/
theorem narrow_at_cut (p : Program) (hv : ValidMatmul4x4 p)
    (budget : opsReadsAbove 16 p + exitReadsAbove 16 p ≤ 20)
    (pre tail : List Inst) (i : Inst) (split : p.ops = pre ++ i :: tail)
    {m next f : Mem} {c c' cf : Nat}
    (hr : runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c))
    (hs : stepInst m c i = some (next,c'))
    (ht : runOps next c' tail = some (f,cf))
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hfull : ∀ x : Fin 32, InSpan linXorMod (pureReads m (i :: tail)) (unitVec x))
    (dual : LinVec → Bool) (zero : dual vZero = false)
    (add : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (kill : ∀ x ∈ pureReads next tail, dual x = false)
    (nonzero : ∃ u, dual (unitVec u) = true) :
    (¬ ∀ k, ∃ j, dual (unitVec (left j k)) = true) ∧
    (¬ ∀ k, ∃ j, dual (unitVec (right k j)) = true) := by
  classical
  have floor := RankLossResult.fixed_cut_reads p 16 pre tail i hr hs ht hcol hfull
    dual zero add kill nonzero
  unfold opsReadsAbove at budget
  rw [split, sumList_append, sumList_ops_eq_countGt_allSrcs,
    sumList_ops_eq_countGt_allSrcs] at budget
  have prior : countGt 16 (allSrcs pre) ≤ 1 := by omega
  have pivot : countGt 16 (allSrcs [i]) ≤ 2 := by
    cases i <;> simp [allSrcs, instSrcs, countGt, b2n] <;>
      (try split) <;> (try split) <;> omega
  have through : countGt 16 (allSrcs (pre ++ [i])) ≤ 3 := by
    rw [allSrcs_append, countGt_append]
    omega
  have split' : p.ops = (pre ++ [i]) ++ tail := by simp [split, List.append_assoc]
  obtain ⟨_,_,_,ff,cc,whole,_⟩ := unpack_valid p hv
  rw [split'] at whole
  obtain ⟨first, cFirst, firstRun, _⟩ := runOps_append (pre ++ [i]) tail whole
  obtain ⟨mid, cMid, midRun, stepRun⟩ := runOps_append pre [i] firstRun
  rw [hr, Option.some.injEq, Prod.mk.injEq] at midRun
  obtain ⟨rfl,rfl⟩ := midRun
  simp only [runOps, hs, Option.some.injEq, Prod.mk.injEq] at stepRun
  obtain ⟨rfl,rfl⟩ := stepRun
  have pastRun := firstRun
  constructor
  · intro h
    let row := fun k => Classical.choose (h k)
    have meets := fun k => Classical.choose_spec (h k)
    have need := full_left_width dual zero add p hv _ _ split' pastRun kill row meets
    omega
  · intro h
    let col := fun k => Classical.choose (h k)
    have meets := fun k => Classical.choose_spec (h k)
    have need := full_right_width dual zero add p hv _ _ split' pastRun kill col meets
    omega

end Matmul4x4.Proofs.OppositePanelDeadline
