import Matmul4x4.Proofs.SaturatedIncidence
import Matmul4x4.Proofs.InversePairingCharacter

namespace Matmul4x4.Proofs.PhysicalMatching
open Pigeonhole Algebra CharacterRows CharacterIntersection SharedImageLeaf TaggedAdjacency
open InverseLeaf InversePairingCharacter

private theorem inverse_symm : ∀ (f : Fin 16) (i j : Fin 32), invForm f i j = invForm f j i := by
  set_option maxRecDepth 20000 in decide +kernel

private theorem dot_comm {n : Nat} (a b : Cube n) : dot a b = dot b a := by
  apply parity_congr
  intro i _
  exact Bool.and_comm _ _

theorem symmetric_pairing (f : Fin 16) (u v : LinVec) :
    pairing v (applyForm (invForm f) u) = pairing u (applyForm (invForm f) v) := by
  change dot v (act (invForm f) u) = dot u (act (invForm f) v)
  rw [dot_act,dot_comm]
  have symm : transpose (invForm f) = invForm f := funext (fun i => funext (fun j => inverse_symm f j i))
  rw [symm]

def matched (f : Fin 16) (r : Row) : Bool :=
  charBit f r.tag && charBit (functional r.u r.v) (inverseCode f)

variable [DecidableEq LinVec]

def incident (x : LinVec) (r : Row) : Bool := bxor (decide (r.u=x)) (decide (r.v=x))

private theorem pos_dot (ks : List LinVec) (u y : LinVec) (hu : u∈ks) :
    dot (position ks u) (act (transpose (directions ks)) y) = pairing u y := by
  rw [dot_comm, ←dot_act, recover_direction ks u hu, dot_comm]
  rfl

omit [DecidableEq LinVec] in
private theorem distribute (a b c : Bool) :
    (bxor a b && c) = bxor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem edge_action (ks : List LinVec) (x u v y : LinVec) (hx : x∈ks)
    (hu : u∈ks) (hv : v∈ks) :
    act (edge ks u v) (act (transpose (directions ks)) y) (index ks x hx) =
    bxor (pairing v y && decide (u=x)) (pairing u y && decide (v=x)) := by
  let z := act (transpose (directions ks)) y
  let ii := index ks x hx
  change parity (finList ks.length) (fun j => bxor (position ks u ii && position ks v j)
    (position ks v ii && position ks u j) && z j) = _
  have move (a b c : Bool) : ((a && b) && c) = ((b && c) && a) := by
    cases a <;> cases b <;> cases c <;> rfl
  simp only [distribute, move (position ks u ii), move (position ks v ii), parity_xor, parity_and]
  change bxor (dot (position ks v) z && position ks u ii)
    (dot (position ks u) z && position ks v ii) = _
  rw [pos_dot ks v y hv, pos_dot ks u y hu, position_index, position_index]

private theorem adjacent_action (ks : List LinVec) (f : Fin 16) (rs : List Row) (i : Fin ks.length)
    (z : Cube ks.length) : act (adjacency ks f rs) z i =
    parity rs (fun r => charBit f r.tag && act (edge ks r.u r.v) z i) := by
  induction rs with
  | nil => simp [act,adjacency]
  | cons r rs ih =>
    cases h : charBit f r.tag with
    | false => simp [adjacency,h,ih,false_bxor]
    | true =>
      simp only [adjacency,h,ite_true,parity_cons,Bool.true_and]
      change parity (finList ks.length) (fun j => bxor (edge ks r.u r.v i j) (adjacency ks f rs i j) && z j) = _
      simp only [distribute, parity_xor]
      change bxor (act (edge ks r.u r.v) z i) (act (adjacency ks f rs) z i) = _
      rw [ih]

private theorem row_bit (f : Fin 16) (r : Row) (x : LinVec) :
    (charBit f r.tag && bxor (pairing r.v (applyForm (invForm f) x) && decide (r.u=x))
      (pairing r.u (applyForm (invForm f) x) && decide (r.v=x))) =
    (matched f r && incident x r) := by
  unfold matched incident
  rw [←pairing_as_character]
  by_cases hu : r.u=x <;> by_cases hv : r.v=x
  · simp [hu,hv,bxor_self]
  · subst x
    simp [hv, bxor_false]
  · rw [←hv, symmetric_pairing f r.v r.u]
    simp_all [false_bxor]
  · simp [hu,hv,false_bxor]

/-- A single four-bit inverse label per physical product supplies its matched bit at both
ends for every selector. At support 32 the incident parity equals physical occupancy. -/
theorem matching_parity (rs : List Row) (ks : List LinVec)
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (forms : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (f : Fin 16) (hf : 0 < f.val) (hsize : (active rs f ks).length = 32) (x : LinVec) :
    parity rs (fun r => matched f r && incident x r) = decide (x ∈ active rs f ks) := by
  let vs := active rs f ks
  have lit := active_cover rs f ks cover
  by_cases hx : x∈vs
  · have factor := (factorization rs f vs lit).trans (forms f)
    have h := congrFun (SaturatedIncidence.square_inverse hsize f hf _ _ factor (position vs x)) (index vs x hx)
    rw [recover_direction vs x hx, position_index, adjacent_action] at h
    have eq := parity_congr rs (f := fun r => charBit f r.tag &&
        act (edge vs r.u r.v) (act (transpose (directions vs)) (applyForm (invForm f) x)) (index vs x hx))
      (g := fun r => matched f r && incident x r) (by
        intro r hr
        cases hbit : charBit f r.tag with
        | false => simp [matched, hbit]
        | true =>
          obtain ⟨hu,hv⟩ := lit r hr hbit
          simpa only [hbit, edge_action vs x r.u r.v _ hx hu hv] using row_bit f r x)
    rw [eq] at h
    simpa [vs,show x∈active rs f ks from hx] using h
  · have empty : parity rs (fun r => matched f r && incident x r) = false := by
      apply Eq.trans _ (parity_false rs)
      apply parity_congr
      intro r hr
      cases bit : charBit f r.tag with
      | false => simp [matched,bit]
      | true =>
        obtain ⟨hu,hv⟩ := lit r hr bit
        have eu : r.u≠x := fun eq => hx (eq ▸ hu)
        have ev : r.v≠x := fun eq => hx (eq ▸ hv)
        simp [incident,eu,ev,false_bxor]
    simpa [vs,show x∉active rs f ks from hx] using empty

#print axioms matching_parity
end Matmul4x4.Proofs.PhysicalMatching
