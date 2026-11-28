import Matmul4x4.Proofs.SmallProductTierCovers

namespace Matmul4x4.Proofs.MixedSupply

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Classical
open Matmul4x4.Proofs.CopyCharge

private def Known (pick : Nat → Prop) (ks : List LinVec) (mem : Mem) :=
  ∀ a v, pick a → memGet mem a = some v → isQZero v → lOfPoly v ≠ vZero → lOfPoly v ∈ ks

private theorem write {pick : Nat → Prop} {ks ks' : List LinVec} {mem : Mem} {d : Nat} {v : Poly}
    (hk : Known pick ks mem) (hsub : ks ⊆ ks')
    (hw : isQZero v → lOfPoly v ≠ vZero → lOfPoly v ∈ ks') : Known pick ks' (memSet mem d v) := by
  intro a w ha hm hz hl
  by_cases he : a = d
  · subst he
    rw [memGet_memSet_eq] at hm
    cases Option.some.inj hm
    exact hw hz hl
  · rw [memGet_memSet_ne _ _ he] at hm
    exact hsub (hk _ _ ha hm hz hl)

private def recordCheap (S d : Nat) (v : Poly) (cheap : List LinVec) :=
  if 0 < d ∧ d ≤ S then lOfPoly v :: cheap else cheap

private theorem recordCheap_subset (S d : Nat) (v : Poly) (cheap : List LinVec) :
    cheap ⊆ recordCheap S d v cheap := by
  intro x hx
  unfold recordCheap
  split
  · exact List.Mem.tail _ hx
  · exact hx

private theorem recordCheap_length (S d : Nat) (v : Poly) (cheap : List LinVec) :
    (recordCheap S d v cheap).length ≤ cheap.length + 1 := by
  unfold recordCheap
  split <;> simp

private theorem write_cheap {S d : Nat} {m : Mem} {v : Poly} {cheap : List LinVec}
    (hk : Known (fun a => 0 < a ∧ a ≤ S) cheap m) :
    Known (fun a => 0 < a ∧ a ≤ S) (recordCheap S d v cheap) (memSet m d v) := by
  intro a w ha hm hz hl
  by_cases he : a = d
  · subst a
    rw [memGet_memSet_eq] at hm
    cases Option.some.inj hm
    simp [recordCheap, ha]
  · rw [memGet_memSet_ne _ _ he] at hm
    exact recordCheap_subset S d v cheap (hk a w ha hm hz hl)

private theorem zero_wedge (v : LinVec) : wedge vZero v = qZero ∧ wedge v vZero = qZero := by
  constructor <;> funext a b <;> simp [wedge, qZero, vZero, bxor]

private def outside (S a : Nat) (v : Poly) : List LinVec :=
  if S < a then [lOfPoly v] else []

private theorem operand_mem {S a : Nat} {v : Poly} {ks : List LinVec} {m : Mem}
    (hk : Known (fun a => 0 < a ∧ a ≤ S) ks m) (hpos : 0 < a) (hm : memGet m a = some v)
    (hz : isQZero v) (hl : lOfPoly v ≠ vZero) : lOfPoly v ∈ outside S a v ∨ lOfPoly v ∈ ks := by
  by_cases h : S < a
  · exact Or.inl (by simp [outside, h])
  · exact Or.inr (hk _ _ ⟨hpos, by omega⟩ hm hz hl)

private theorem outside_cost {S s t : Nat} {v w : Poly} {m : Mem}
    (hs : memGet m s = some v) (ht : memGet m t = some w) (hz : isQZero v) (hw : isQZero w) :
    (outside S s v).length + (outside S t w).length = readPredCount isQZero S m [s,t] := by
  by_cases h₁ : S < s <;> by_cases h₂ : S < t <;>
    simp [outside, readPredCount, sumList, hs, ht, hz, hw, h₁, h₂, b2n]


private theorem write_prop {P : Poly → Prop} {m : Mem} {d : Nat} {v : Poly}
    (h : ∀ a w, memGet m a = some w → P w) (hv : P v) :
    ∀ a w, memGet (memSet m d v) a = some w → P w := by
  intro a w hw
  by_cases e : a = d
  · subst a
    rw [memGet_memSet_eq] at hw
    cases Option.some.inj hw
    exact hv
  · rw [memGet_memSet_ne _ _ e] at hw
    exact h _ _ hw

private theorem qadd_zero (x : QuadForm) : qAdd x qZero = x := by
  funext a b; exact bxor_false (x a b)

private theorem zero_qadd (x : QuadForm) : qAdd qZero x = x := by
  funext a b; exact false_bxor (x a b)

private theorem read_pair_zero {m : Mem} {s t : Nat} {v w : Poly}
    (hs : 0 < s) (ht : 0 < t) (hv : memGet m s = some v) (hw : memGet m t = some w)
    (hzv : isQZero v) (hzw : isQZero w) :
    readPredCount isQZero 0 m [s,t] = 2 := by
  simp [readPredCount, sumList, hv, hw, hs, ht, hzv, hzw, b2n]

/-- One pure source and one quadratic source consume a linear read without
making a new linear direction available. -/
noncomputable def mixed : Mem → List Inst → Nat
  | _, [] => 0
  | m, i :: rest =>
    (if isAddSub i then if readPredCount isQZero 0 m (instSrcs i) = 1 then 1 else 0 else 0) +
      match stepInst m 0 i with
      | some (m', _) => mixed m' rest
      | none => 0

private theorem charge_le (r : Nat) : (if r = 1 then 1 else 0) ≤ r := by
  split <;> omega

private theorem source_count {m : Mem} {s t : Nat} {v w : Poly}
    (hs : 0 < s) (ht : 0 < t) (hm : memGet m s = some v) (hn : memGet m t = some w) :
    readPredCount isQZero 0 m [s,t] =
      (if isQZero v then 1 else 0) + (if isQZero w then 1 else 0) := by
  by_cases hv : isQZero v <;> by_cases hw : isQZero w <;>
    simp [readPredCount, sumList, hm, hn, hs, ht, hv, hw, b2n]

private theorem linear_no_mix {v w z : Poly}
    (hq : qOfPoly z = qAdd (qOfPoly v) (qOfPoly w)) (hz : isQZero z) :
    (if isQZero v then 1 else 0) + (if isQZero w then 1 else 0) ≠ (1 : Nat) := by
  by_cases hv : isQZero v <;> by_cases hw : isQZero w
  · simp [hv,hw]
  · exact False.elim (hw (by simpa [isQZero, show qOfPoly v = qZero from hv, zero_qadd] using hq.symm.trans hz))
  · exact False.elim (hv (by simpa [isQZero, show qOfPoly w = qZero from hw, qadd_zero] using hq.symm.trans hz))
  · simp [hv,hw]


/-- Only an ADD/SUB with exactly one pure source injects a direction. -/
private noncomputable def injection (m : Mem) (i : Inst) : List LinVec :=
  match i with
  | .add _ s t | .sub _ s t =>
    match memGet m s, memGet m t with
    | some u, some v =>
      if isQZero u then (if isQZero v then [] else [lOfPoly u])
      else (if isQZero v then [lOfPoly v] else [])
    | _, _ => []
  | _ => []

private noncomputable def injections : Mem → List Inst → List LinVec
  | _, [] => []
  | m, i :: rest => injection m i ++
    match stepInst m 0 i with
    | some (m', _) => injections m' rest
    | none => []

private def QuadSpan (gs : List LinVec) (m : Mem) :=
  ∀ a v, memGet m a = some v → ¬ isQZero v → InSpan linXorMod gs (lOfPoly v)

private def candidates (gs : List LinVec) : List LinVec :=
  List.ofFn fun i : Fin (2^gs.length - 1) => comb linXorMod gs (i.val+1)

private theorem in_candidates {gs : List LinVec} {x : LinVec}
    (hs : InSpan linXorMod gs x) (hn : x ≠ vZero) : x ∈ candidates gs := by
  obtain ⟨mask, hmask, rfl⟩ := hs
  have hp : mask ≠ 0 := by
    intro h
    subst mask
    exact hn (comb_zero _ _)
  exact List.mem_ofFn.mpr ⟨⟨mask-1, by omega⟩, by
    change comb linXorMod gs (mask-1+1) = comb linXorMod gs mask
    rw [show mask-1+1 = mask by omega]⟩

private theorem injections_length (m : Mem) (ops : List Inst)
    {c cf : Nat} {f : Mem} (hr : runOps m c ops = some (f,cf)) :
    (injections m ops).length = mixed m ops := by
  induction ops generalizing m c with
  | nil => rfl
  | cons i rest ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some mc =>
      rcases mc with ⟨m', c'⟩
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have tail := ih m' hr
      have hsrc := (stepInst_srcs_pos hs).2
      cases i with
      | copy | mul => simp [mixed, injections, injection, isAddSub, hs0, tail]
      | add d s t | sub d s t =>
        obtain ⟨u,v,hu,hv,_⟩ := by first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
        have hreads := source_count (hsrc s (by simp [instSrcs])).1
          (hsrc t (by simp [instSrcs])).1 hu hv
        by_cases hqu : isQZero u <;> by_cases hqv : isQZero v <;>
          simp [mixed, injections, injection, isAddSub, hs0, tail, hu, hv, instSrcs, hreads, hqu, hqv]

private theorem qspan_add {gs : List LinVec} {m : Mem} {s t : Nat} {u v z : Poly}
    (hspan : QuadSpan gs m) (hu : memGet m s = some u) (hv : memGet m t = some v)
    (hq : qOfPoly z = qAdd (qOfPoly u) (qOfPoly v))
    (hl : lOfPoly z = vAdd (lOfPoly u) (lOfPoly v))
    (hi : (isQZero u → ¬ isQZero v → lOfPoly u ∈ gs) ∧
      (¬ isQZero u → isQZero v → lOfPoly v ∈ gs))
    (hn : ¬ isQZero z) : InSpan linXorMod gs (lOfPoly z) := by
  rw [hl]
  apply inSpan_add linXorMod gs
  · by_cases h : isQZero u
    · apply inSpan_mem linXorMod gs (hi.1 h ?_)
      intro h'
      apply hn
      simpa [isQZero, show qOfPoly u = qZero from h, show qOfPoly v = qZero from h', qadd_zero] using hq
    · exact hspan _ _ hu h
  · by_cases h : isQZero v
    · apply inSpan_mem linXorMod gs (hi.2 ?_ h)
      intro h'
      apply hn
      simpa [isQZero, show qOfPoly u = qZero from h', show qOfPoly v = qZero from h, qadd_zero] using hq
    · exact hspan _ _ hv h
end Matmul4x4.Proofs.MixedSupply
