import Matmul4x4.Proofs.UnopenedMatching
import Matmul4x4.Proofs.CharacterRows
import Matmul4x4.Proofs.ExactProducts
import Matmul4x4.Proofs.LoomisWhitney
import Matmul4x4.Proofs.SuffixTrace

namespace Matmul4x4.Proofs.CutMatching

open Matmul4x4.Spec Algebra FourUse CharacterRows SuffixTrace UnopenedMatching
open SpaceTime Pigeonhole TierDecomp LoomisWhitney

/-- The exact essential collector retains the same suffix occurrences at a cut.
Prefix slots are still selected against the original output liveness. -/
theorem exact_split (pre post : List Inst) (outs : List Nat)
    {m n : Mem} {c cn : Nat} (run : runOps m c pre = some (n,cn))
    (degrees : ∀ a v, memGet m a = some v → ValidDeg v) :
    ∃ front, collectEssMulWedgesExact m (pre ++ post) outs =
      front ++ collectEssMulWedgesExact n post outs ∧ front.length ≤ pre.length ∧
      ∀ w ∈ front, w.1 ∈ pureReads m pre ∧ w.2 ∈ pureReads m pre := by
  classical
  induction pre generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨[], rfl, by simp, by simp⟩
  | cons i pre ih =>
    simp only [runOps] at run
    cases hs : stepInst m c i with
    | none => simp [hs] at run
    | some pair =>
      obtain ⟨next,k⟩ := pair
      rw [hs] at run
      obtain ⟨front, eq, length, pure⟩ := ih run (stepInst_preserves_validDeg degrees hs)
      obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
      have skip : ∀ w ∈ front, w.1 ∈ pureReads m (i :: pre) ∧
          w.2 ∈ pureReads m (i :: pre) := by
        intro w hw
        rw [pureReads_cons hs]
        exact ⟨List.mem_append_right _ (pure w hw).1, List.mem_append_right _ (pure w hw).2⟩
      cases i with
      | add | sub | copy =>
        exact ⟨front, by simpa only [List.cons_append, collectEssMulWedgesExact, hs0] using eq,
          by simp; omega, skip⟩
      | mul d a b =>
        obtain ⟨x,y,z,hx,hy,hprod,rfl⟩ := stepInst_mul_inv hs
        simp only [List.cons_append, collectEssMulWedgesExact, hs0, hx, hy,
          memGet_memSet_eq]
        split
        · rename_i hused
          refine ⟨(lOfPoly x,lOfPoly y) :: front, by rw [eq]; rfl, by simp; omega, ?_⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · rw [pureReads_cons hs]
            obtain ⟨_,_,_,hq⟩ := polyMulChecked_props
              (degrees a x hx) (degrees b y hy) hprod
            obtain ⟨hqx,hqy⟩ := hq (@of_decide_eq_true _ _ hused).2
            exact ⟨List.mem_append_left _ (stepPure_mem (by simp [instSrcs]) hx hqx),
              List.mem_append_left _ (stepPure_mem (by simp [instSrcs]) hy hqy)⟩
          · exact skip w hw
        · exact ⟨front, eq, by simp; omega, skip⟩

def chosen (f : Fin 16) (rs : List Row) : List (LinVec × LinVec) :=
  (rs.filter (fun r => charBit f r.tag)).map (fun r => (r.u,r.v))

private theorem chosen_sum (f : Fin 16) (rs : List Row) :
    sumWedges (chosen f rs) = selected f rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases h : charBit f r.tag <;>
      simp [chosen, h, selected, sumWedges, ← ih]

/-- The character quota splits the very same row list used by the
endpoint census. The prefix may be certified quiet by inspection of
the pure reads of that run. -/
theorem tagged_quota (pre post : List Inst) (outs : List Nat)
    {m n : Mem} {c cn : Nat} (run : runOps m c pre = some (n,cn))
    (degrees : ∀ a v, memGet m a = some v → ValidDeg v)
    (rs : List Row) (order : rs.map (fun r => (r.u,r.v)) =
      collectEssMulWedgesExact m (pre ++ post) outs)
    (f : Fin 16) {k : Nat} (a b : Fin k → Fin 32)
    (hb : ∀ i j, b i = b j → i = j) (hab : ∀ i j, a i ≠ b j)
    (quiet : ∀ x ∈ pureReads m pre, ∀ i, x (a i) = false)
    (target : ∀ i, iota (selected f rs) (a i) = unitVec (b i)) :
    ∃ front back, rs = front ++ back ∧
      back.map (fun r => (r.u,r.v)) = collectEssMulWedgesExact n post outs ∧
      k ≤ ((chosen f back).filter (touches a)).length := by
  obtain ⟨ws,eq,_,pure⟩ := exact_split pre post outs run degrees
  obtain ⟨front,back,split,hfront,hback⟩ := List.map_eq_append_iff.mp (order.trans eq)
  refine ⟨front,back,split,hback,unopened_matching_quota (chosen f front) (chosen f back)
    a b hb hab ?_ ?_⟩
  · intro w hw
    have mem : w ∈ ws := by
      rw [← hfront]
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
      exact List.mem_map.mpr ⟨r,(List.mem_filter.mp hr).1,rfl⟩
    apply Bool.eq_false_iff.mpr
    intro touch
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp touch
    rw [quiet _ (pure w mem).1 i, quiet _ (pure w mem).2 i] at hi
    cases hi
  · intro i
    have eqChosen : chosen f front ++ chosen f back = chosen f rs := by
      rw [split]
      simp [chosen, List.filter_append, List.map_append]
    simpa only [eqChosen, chosen_sum] using target i

/-- A singleton separator has four independent output contractions. With
the tail annihilating that coordinate, at least three touching essential
products must already occur in the prefix before the pivot. -/
theorem singleton_prefix_charge (p : Program) (hv : ValidMatmul4x4 p)
    (pre tail : List Inst) (i : Inst) (split : p.ops = pre ++ i :: tail)
    {m n : Mem} {c cn : Nat} (run : runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c))
    (pivot : stepInst m c i = some (n,cn))
    {f : Mem} {cf : Nat} (finish : runOps n cn tail = some (f,cf))
    (u : Fin 32) (kill : ∀ v ∈ pureReads n tail, v u = false) :
    ∃ front, collectEssMulWedgesExact (p.inputs.zip (symbolicInputs 4)) p.ops p.outputs =
        front ++ collectEssMulWedgesExact m (i :: tail) p.outputs ∧
      3 ≤ (front.filter (hasU u)).length ∧
      ∀ w ∈ front, w.1 ∈ pureReads (p.inputs.zip (symbolicInputs 4)) pre ∧
        w.2 ∈ pureReads (p.inputs.zip (symbolicInputs 4)) pre := by
  have initial a v h := (initMem_validDeg_and_qZero p.inputs a v h).1
  have middle := runOps_preserves_validDeg pre run initial
  have after := stepInst_preserves_validDeg middle pivot
  have headRun : runOps m c [i] = some (n,cn) := by simp [runOps,pivot]
  obtain ⟨front,eq,_,pure⟩ := exact_split pre (i :: tail) p.outputs run initial
  rw [← split] at eq
  obtain ⟨head,headEq,headLen,_⟩ := exact_split [i] tail p.outputs headRun middle
  obtain ⟨rest,restEq,_,restPure⟩ := exact_split tail [] p.outputs finish after
  simp only [List.append_nil, collectEssMulWedgesExact] at restEq
  have empty : rest.filter (hasU u) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨mem,hit⟩ := List.mem_filter.mp hw
    obtain ⟨l,r⟩ := restPure w mem
    simp [hasU, kill _ l, kill _ r] at hit
  obtain ⟨_,_,_,_,_,all,col⟩ := unpack_valid p hv
  have count := wedges_filter_hasU_ge_4 u _ (ExactProducts.spans_outputs p all col)
  have headCount := List.length_filter_le (p := hasU u) head
  rw [eq, show i :: tail = [i] ++ tail by rfl, headEq, restEq, List.filter_append,
    List.filter_append, empty] at count
  simp only [List.length_append, List.length_nil, List.append_nil, List.length_cons] at *
  exact ⟨front,eq,by omega,pure⟩

end Matmul4x4.Proofs.CutMatching
