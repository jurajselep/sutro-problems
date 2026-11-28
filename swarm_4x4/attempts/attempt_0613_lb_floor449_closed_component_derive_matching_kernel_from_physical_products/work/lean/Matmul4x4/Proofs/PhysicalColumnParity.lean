import Matmul4x4.Proofs.MatchingEndpoints
import Matmul4x4.Proofs.ClosedPairClass

namespace Matmul4x4.Proofs.PhysicalColumnParity
open Pigeonhole Algebra CharacterRows CharacterIntersection SharedImageLeaf TaggedAdjacency MatchingEndpoints

private theorem coord {α : Type} [DecidableEq α] (xs : List α) (hn : xs.Nodup) (i : α) :
    parity xs (fun j => decide (i=j)) = decide (i∈xs) := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [parity_cons, ih (List.nodup_cons.mp hn).2]
    by_cases h : i=j
    · subst j; simp [(List.nodup_cons.mp hn).1,bxor_false]
    · simp [h,false_bxor]

variable [DecidableEq LinVec]
private theorem pos (ks : List LinVec) (len : ks.length=32) (u : LinVec) (hu : u∈ks) :
    parity (finList ks.length) (position ks u)=true := by
  let i := index ks u hu
  have nd : (finList ks.length).Nodup := by rw [len]; decide
  have h := coord (finList ks.length) nd i
  rw [←show decide (i∈finList ks.length)=true by simp [mem_finList],←h]
  apply parity_congr
  intro j _
  change (i.val==j.val)=decide (i=j)
  rw [Bool.beq_eq_decide_eq]
  simp [Fin.ext_iff]

private theorem parity_col (ks : List LinVec) (len : ks.length=32) (x : LinVec) (hx : x∈ks)
    (u v : LinVec) (hu : u∈ks) (hv : v∈ks) :
    parity (finList ks.length) (fun i => edge ks u v i (index ks x hx)) =
      bxor (decide (v=x)) (decide (u=x)) := by
  change parity _ (fun i => bxor (position ks u i && position ks v (index ks x hx))
    (position ks v i && position ks u (index ks x hx))) = _
  rw [parity_xor,parity_and,parity_and,pos ks len u hu,pos ks len v hv,position_index,position_index]
  simp

omit [DecidableEq LinVec] in
private theorem app {α : Type} (xs ys : List α) (f : α → Bool) :
    parity (xs++ys) f = bxor (parity xs f) (parity ys f) := by
  induction xs with
  | nil => simp [false_bxor]
  | cons x xs ih => simp [ih,bxor_assoc]

omit [DecidableEq LinVec] in
private theorem filt {α : Type} (xs : List α) (c : α → Bool) (a : α → Label) (b : Label → Bool) :
    parity ((xs.filter c).map a) b = parity xs (fun x => c x && b (a x)) := by
  induction xs with
  | nil => rfl
  | cons y ys ih => cases h : c y <;> simp [h,ih,false_bxor]

/-- Summing an adjacency column modulo two counts both ends of each
selected physical product. Parallel edges and loops cancel correctly. -/
theorem column (ks : List LinVec) (len : ks.length=32) (rs : List Row) (f : Fin 16)
    (cover : ∀ r∈rs, charBit f r.tag=true → r.u∈ks ∧ r.v∈ks) (x : LinVec) (hx : x∈ks) :
    parity (finList ks.length) (fun i => adjacency ks f rs i (index ks x hx)) =
      parity (ends rs x) (visible f) := by
  simp only [adjacency_entry,ends,app,filt,←parity_xor]
  rw [parity_swap]
  apply parity_congr
  intro r hr
  change parity _ (fun k => charBit f r.tag && edge ks r.u r.v k (index ks x hx)) =
    bxor ((r.u==x) && charBit f r.tag) ((r.v==x) && charBit f r.tag)
  cases h : charBit f r.tag with
  | false => simp [bxor_false]
  | true =>
    obtain ⟨hu,hv⟩ := cover r hr h
    simp only [Bool.true_and,Bool.and_true,parity_col ks len x hx r.u r.v hu hv,Bool.beq_eq_decide_eq]
    exact bxor_comm _ _

#print axioms column
end Matmul4x4.Proofs.PhysicalColumnParity
