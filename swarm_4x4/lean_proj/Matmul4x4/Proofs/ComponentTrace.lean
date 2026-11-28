import Matmul4x4.Proofs.ComponentHall
import Matmul4x4.Proofs.MixedSupply

namespace Matmul4x4.Proofs.ComponentTrace

open Classical Matmul4x4.Spec Algebra Pigeonhole FourUse CopyCharge SpaceTime UntouchedRank TierDecomp

/-- Label 32 is the component that holds linear parts of quadratic values. -/
structure Partition where
  label : Fin 32 → Nat
  kept : List Nat
  distinct : kept.Nodup
  domain : ∀ u, label u = 32 ∨ label u ∈ kept
  representative : ∀ k ∈ kept, ∃ u : Fin 32, u.val = k ∧ label u = k

def Partition.Supports (p : Partition) (k : Nat) (v : LinVec) : Prop :=
  ∀ u, v u = true → p.label u = k

def Partition.Confined (p : Partition) (v : LinVec) : Prop := ∃ k, p.Supports k v

def Partition.Holds (p : Partition) (m : Mem) : Prop :=
  ∀ a v, memGet m a = some v →
    ∃ k, p.Supports k (lOfPoly v) ∧ (k = 32 ∨ k ∈ p.kept) ∧ (¬ isQZero v → k = 32)

def Partition.Coarsens (p q : Partition) : Prop :=
  ∃ g : Nat → Nat, g 32 = 32 ∧ ∀ u, q.label u = g (p.label u)

theorem Coarsens.refl (p : Partition) : Partition.Coarsens p p := ⟨id, rfl, fun _ => rfl⟩

theorem Coarsens.trans {p q r : Partition} (h : Partition.Coarsens p q) (j : Partition.Coarsens q r) :
    p.Coarsens r := by
  obtain ⟨g,hg,h⟩ := h
  obtain ⟨f,hf,j⟩ := j
  exact ⟨f ∘ g, by simp [hg,hf], fun u => by simp [j u,h u]⟩

theorem Coarsens.confined {p q : Partition} (h : Partition.Coarsens p q) {v : LinVec}
    (hv : p.Confined v) : q.Confined v := by
  obtain ⟨g,_,h⟩ := h
  obtain ⟨k,hk⟩ := hv
  exact ⟨g k, fun u hu => by rw [h u,hk u hu]⟩

def initial : Partition where
  label := Fin.val
  kept := List.range 32
  distinct := List.nodup_range
  domain u := Or.inr (List.mem_range.mpr u.isLt)
  representative k h := ⟨⟨k,List.mem_range.mp h⟩,rfl,rfl⟩

private theorem initial_holds (inputs : List Nat) (hlen : inputs.length = 32) :
    initial.Holds (inputs.zip (symbolicInputs 4)) := by
  intro a v hm
  obtain ⟨i,hi,_,hv⟩ := memGet_zip_index
    (vs := symbolicInputs 4)
    (by simpa [hlen] using (show (symbolicInputs 4).length = 32 by rfl).symm) hm
  rw [hlen] at hi
  refine ⟨i, ?_, Or.inr (List.mem_range.mpr hi), ?_⟩
  · intro u hu
    rw [← hv, lOfPoly_symbolicInputs4 hi] at hu
    exact (eq_of_beq hu).symm
  · intro bad
    exact False.elim (bad (initMem_validDeg_and_qZero inputs a v hm).2)

private theorem write {p : Partition} {m : Mem} {d : Nat} {z : Poly}
    (h : p.Holds m) (hz : ∃ k, p.Supports k (lOfPoly z) ∧
      (k = 32 ∨ k ∈ p.kept) ∧ (¬ isQZero z → k = 32)) : p.Holds (memSet m d z) := by
  intro a v hv
  by_cases eq : a = d
  · subst a
    rw [memGet_memSet_eq, Option.some.injEq] at hv
    exact hv ▸ hz
  · rw [memGet_memSet_ne m z eq] at hv
    exact h a v hv

private def replace (src dst : Nat) (k : Nat) : Nat := if k = src then dst else k

private theorem replace_ok {p : Partition} {a b : Nat}
    (ha : a ∈ p.kept) (hab : a ≠ b) (hb : b = 32 ∨ b ∈ p.kept)
    {k : Nat} (hk : k = 32 ∨ k ∈ p.kept) :
    replace a b k = 32 ∨ replace a b k ∈ p.kept.erase a := by
  by_cases e : k = a
  · subst k
    simpa [replace, List.mem_erase_of_ne (Ne.symm hab)] using hb
  · simpa [replace,e,List.mem_erase_of_ne e] using hk

private def merge (p : Partition) (a b : Nat)
    (ha : a ∈ p.kept) (hab : a ≠ b) (hb : b = 32 ∨ b ∈ p.kept) : Partition where
  label u := replace a b (p.label u)
  kept := p.kept.erase a
  distinct := p.distinct.erase a
  domain u := replace_ok ha hab hb (p.domain u)
  representative k hk := by
    obtain ⟨u,hu,hk'⟩ := p.representative k (List.mem_of_mem_erase hk)
    have hn : k ≠ a := by
      intro e
      exact (List.Nodup.not_mem_erase p.distinct) (e ▸ hk)
    exact ⟨u,hu,by simp [replace,hk',hn]⟩

private theorem merge_holds {p : Partition} {m : Mem} {a b : Nat}
    (ha : a ∈ p.kept) (hab : a ≠ b) (hb : b = 32 ∨ b ∈ p.kept) (h : p.Holds m) :
    (merge p a b ha hab hb).Holds m := by
  have h32 : a ≠ 32 := by
    obtain ⟨u,rfl,_⟩ := p.representative a ha
    exact Nat.ne_of_lt u.isLt
  intro addr v hv
  obtain ⟨k,hk,hd,hq⟩ := h addr v hv
  refine ⟨replace a b k, fun u hu => congrArg (replace a b) (hk u hu), replace_ok ha hab hb hd, ?_⟩
  intro hn
  simp [hq hn, replace, Ne.symm h32]

private theorem xor_support {p : Partition} {k : Nat} {v w : LinVec}
    (hv : p.Supports k v) (hw : p.Supports k w) : p.Supports k (vAdd v w) := by
  intro u h
  cases hvu : v u <;> cases hwu : w u <;> simp [vAdd,hvu,hwu,bxor] at h
  · exact hw u hwu
  · exact hv u hvu

private theorem same_write {p : Partition} {m : Mem} {d : Nat} {v w z : Poly} {k : Nat}
    (h : p.Holds m) (hv : p.Supports k (lOfPoly v)) (hw : p.Supports k (lOfPoly w))
    (hk : k = 32 ∨ k ∈ p.kept) (hz : lOfPoly z = vAdd (lOfPoly v) (lOfPoly w))
    (hq : ¬ isQZero z → k = 32) : p.Holds (memSet m d z) :=
  write h ⟨k, hz.symm ▸ xor_support hv hw, hk, hq⟩

private theorem join_write {p : Partition} {m : Mem} {d : Nat} {v w z : Poly} {a b : Nat}
    (h : p.Holds m) (hv : p.Supports a (lOfPoly v)) (hw : p.Supports b (lOfPoly w))
    (ha : a ∈ p.kept) (hab : a ≠ b) (hb : b = 32 ∨ b ∈ p.kept)
    (hz : lOfPoly z = vAdd (lOfPoly v) (lOfPoly w))
    (hq : ¬ isQZero z → b = 32) :
    ∃ q : Partition, p.Coarsens q ∧ q.Holds (memSet m d z) ∧ p.kept.length ≤ q.kept.length + 1 := by
  let q := merge p a b ha hab hb
  have h32 : a ≠ 32 := by
    obtain ⟨u,rfl,_⟩ := p.representative a ha
    exact Nat.ne_of_lt u.isLt
  refine ⟨q, ⟨replace a b, by simp [replace,Ne.symm h32], fun _ => rfl⟩, ?_, ?_⟩
  · refine same_write (merge_holds ha hab hb h) ?_ ?_ (replace_ok ha hab hb hb) hz ?_
    · intro u hu
      change replace a b (p.label u) = replace a b b
      simp [replace, hv u hu, Ne.symm hab]
    · exact fun u hu => congrArg (replace a b) (hw u hu)
    · intro hn
      simp [replace,hq hn,Ne.symm h32]
  · change p.kept.length ≤ (p.kept.erase a).length + 1
    rw [List.length_erase_of_mem ha]
    omega

private theorem binary_write {p : Partition} {m : Mem} {d s t : Nat} {v w z : Poly}
    (h : p.Holds m) (hv : memGet m s = some v) (hw : memGet m t = some w)
    (hz : lOfPoly z = vAdd (lOfPoly v) (lOfPoly w))
    (hq : qOfPoly z = qAdd (qOfPoly v) (qOfPoly w)) :
    ∃ q : Partition, p.Coarsens q ∧ q.Holds (memSet m d z) ∧
      p.kept.length ≤ q.kept.length + (if isQZero v ∨ isQZero w then 1 else 0) := by
  classical
  obtain ⟨a,av,ad,aq⟩ := h s v hv
  obtain ⟨b,bv,bd,bq⟩ := h t w hw
  have zeroResult (x : isQZero v) (y : isQZero w) : isQZero z := by
    change qOfPoly z = qZero
    rw [hq, show qOfPoly v = qZero from x, show qOfPoly w = qZero from y]
    rfl
  by_cases eq : a = b
  · subst b
    refine ⟨p, Coarsens.refl p, same_write h av bv ad hz ?_, by omega⟩
    intro hn
    by_cases x : isQZero v
    · exact bq (fun y => hn (zeroResult x y))
    · exact aq x
  · have somePure : isQZero v ∨ isQZero w := by
      by_cases x : isQZero v
      · exact Or.inl x
      · exact Or.inr (Classical.byContradiction (fun y => eq ((aq x).trans (bq y).symm)))
    simp only [ite_eq_left somePure]
    rcases ad with ax | ax
    · have bz : b ≠ 32 := fun he => eq (ax.trans he.symm)
      have hx := join_write (d := d) h bv av (bd.resolve_left bz) (Ne.symm eq) (Or.inl ax)
        (by rw [hz]; funext i; cases hvb : lOfPoly v i <;> cases hwb : lOfPoly w i <;> simp [vAdd,bxor,hvb,hwb]) (fun _ => ax)
      exact hx
    · exact join_write h av bv ax eq bd hz (fun hn => by
        by_cases x : isQZero v
        · exact bq (fun y => hn (zeroResult x y))
        · obtain ⟨u,hu,_⟩ := p.representative a ax
          have lt := u.isLt
          exact False.elim (Nat.ne_of_lt (hu ▸ lt) (aq x)))

private theorem source_count {m : Mem} {s t : Nat} {v w : Poly}
    (hs : 0 < s) (ht : 0 < t) (hv : memGet m s = some v) (hw : memGet m t = some w) :
    readPredCount isQZero 0 m [s,t] =
      (if isQZero v then 1 else 0) + (if isQZero w then 1 else 0) := by
  by_cases x : isQZero v <;> by_cases y : isQZero w <;>
    simp [readPredCount, sumList, hs, ht, hv, hw, x,y,b2n]

theorem scan (ops : List Inst) :
    ∀ {m f : Mem} {c cf : Nat} (out : List Nat) (p : Partition),
      runOps m c ops = some (f,cf) →
      (∀ a v, memGet m a = some v → ValidDeg v) → p.Holds m →
      ∃ q : Partition, p.Coarsens q ∧
        (∀ w ∈ collectEssMulWedgesExact m ops out, q.Confined w.1 ∧ q.Confined w.2) ∧
        2*p.kept.length ≤ 2*q.kept.length + traceAddSubQZero m ops + MixedSupply.mixed m ops := by
  induction ops with
  | nil =>
    intro m f c cf out p _ _ _
    exact ⟨p, Coarsens.refl p, by simp [collectEssMulWedgesExact],
      by simp [traceAddSubQZero,MixedSupply.mixed]⟩
  | cons inst rest ih =>
    intro m f c cf out p hr hd hp
    unfold runOps at hr
    cases hs : stepInst m c inst with
    | none => rw [hs] at hr; cases hr
    | some mc =>
      rcases mc with ⟨m', c'⟩
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have hd' := stepInst_preserves_validDeg hd hs
      have hsrc := (stepInst_srcs_pos hs).2
      cases inst with
      | copy d s =>
        obtain ⟨v, hm, rfl⟩ := stepInst_copy_inv hs
        obtain ⟨q,hq,hmem,hpay⟩ := ih out p hr hd' (write hp (hp _ _ hm))
        exact ⟨q,hq,by simpa [collectEssMulWedgesExact,hs0] using hmem,
          by simpa [traceAddSubQZero,MixedSupply.mixed,isAddSub,hs0] using hpay⟩
      | mul d s t =>
        obtain ⟨v,w,z,hv,hw,hz,rfl⟩ := stepInst_mul_inv hs
        have lin := (polyMulChecked_props (hd _ _ hv) (hd _ _ hw) hz).2.1
        have hnew : p.Holds (memSet m d z) :=
          write hp ⟨32, (by rw [lin]; intro u hu; cases hu), Or.inl rfl, fun _ => rfl⟩
        obtain ⟨q,hq,hmem,hpay⟩ := ih out p hr hd' hnew
        refine ⟨q,hq,?_,by simpa [traceAddSubQZero,MixedSupply.mixed,isAddSub,hs0] using hpay⟩
        simp only [collectEssMulWedgesExact,hs0,hv,hw,memGet_memSet_eq]
        split
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · obtain ⟨k,hk,_,_⟩ := hp _ _ hv
            obtain ⟨j,hj,_,_⟩ := hp _ _ hw
            exact ⟨Coarsens.confined hq ⟨k,hk⟩,Coarsens.confined hq ⟨j,hj⟩⟩
          · exact hmem _ hx
        · exact hmem
      | add d s t | sub d s t =>
        have hspos := (hsrc s (by simp [instSrcs])).1
        have htpos := (hsrc t (by simp [instSrcs])).1
        obtain ⟨v,w,hv,hw,rfl⟩ := by first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
        first
        | let z := polyAdd v w
          change runOps (memSet m d z) c' rest = some (f,cf) at hr
        | let z := polySub v w
          change runOps (memSet m d z) c' rest = some (f,cf) at hr
        have hz : lOfPoly z = vAdd (lOfPoly v) (lOfPoly w) := by
          first | exact lOfPoly_polyAdd v w | exact lOfPoly_polySub v w
        have hq : qOfPoly z = qAdd (qOfPoly v) (qOfPoly w) := by
          first | exact qOfPoly_polyAdd v w | exact qOfPoly_polySub v w
        obtain ⟨mid,coarse,hold,loss⟩ := binary_write (d := d) hp hv hw hz hq
        obtain ⟨q,hq',hmem,hpay⟩ := ih out mid hr hd' hold
        refine ⟨q,Coarsens.trans coarse hq',by simpa [collectEssMulWedgesExact,hs0] using hmem,?_⟩
        simp only [traceAddSubQZero,MixedSupply.mixed,isAddSub,hs0,ite_true,instSrcs]
        simp only [source_count hspos htpos hv hw]
        dsimp only [z] at hpay
        by_cases x : isQZero v <;> by_cases y : isQZero w <;> simp [x,y] at loss ⊢ <;> omega

theorem program_partition (p : Program) (hv : ValidMatmul4x4 p) :
    let m := p.inputs.zip (symbolicInputs 4)
    ∃ q : Partition,
      (∀ w ∈ collectEssMulWedgesExact m p.ops p.outputs, q.Confined w.1 ∧ q.Confined w.2) ∧
      64 ≤ 2*q.kept.length + traceAddSubQZero m p.ops + MixedSupply.mixed m p.ops := by
  obtain ⟨hlen,_,_,_,_,hr,_⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨q,_,hmem,hpay⟩ := scan p.ops p.outputs initial hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1) (initial_holds p.inputs hlen)
  exact ⟨q,hmem,hpay⟩

end Matmul4x4.Proofs.ComponentTrace
