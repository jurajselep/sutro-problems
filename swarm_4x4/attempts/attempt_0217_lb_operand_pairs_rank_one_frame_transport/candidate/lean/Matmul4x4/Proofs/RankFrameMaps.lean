import Matmul4x4.Proofs.RankFrameAlgebra

namespace Matmul4x4.Proofs.RankFrameMaps
open RankFrameAlgebra
abbrev F := Fin 16
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def bits (a : F) : V4 := fun i => a.val.testBit i.val
def entry (word : Nat) : Mat := fun i j => word.testBit (4*i.val+j.val)

/-- Each four-bit vector is completed by the first admissible independent
standard basis rows, producing an invertible binary matrix. -/
def frame (a : F) : Mat := entry ((#[33825,33825,33810,33811,33300,33301,33302,33303,16920,16921,16922,16923,16924,16925,16926,16927] : Array Nat)[a.val]?.getD 0)
def unframe (a : F) : Mat := entry ((#[33825,33825,33810,33842,33090,33602,34114,34626,6210,14402,22594,30786,38978,47170,55362,63554] : Array Nat)[a.val]?.getD 0)

private theorem check : ∀ a : F, ∀ i j : I, mul (frame a) (unframe a) i j=idM i j ∧
    mul (unframe a) (frame a) i j=idM i j := by decide +kernel

theorem inverse (a : F) : Inverse (frame a) (unframe a) :=
  ⟨funext (fun i => funext (fun j => (check a i j).1)),funext (fun i => funext (fun j => (check a i j).2))⟩

private theorem first : ∀ a : F, a.val≠0 → ∀ j : I, frame a 0 j=bits a j := by decide +kernel

theorem first_row (a : F) (ha : a.val≠0) : applyV (base 0) (frame a)=bits a :=
  (base_apply (frame a) 0).trans (funext (first a ha))

/-- Selection expressed using actual two-sided inverses of row maps. -/
def Selected (a b : V4) (m : Mat) : Prop := ∃ g : V4→V4,
  (∀ x, g (applyV x m)=x) ∧ (∀ y, applyV (g y) m=y) ∧ dot (g a) b=true

/-- Given the actual inverse A, the selector is precisely the Frobenius
pairing with the physical tag a bᵀ on A. -/
theorem selected_inverse (a b : V4) (m ai : Mat) (h : Inverse m ai) :
    Selected a b m ↔ frob (outer a b) ai=true := by
  rw [frob_outer]
  constructor
  · rintro ⟨g,l,_,visible⟩
    have eq := l (applyV a ai)
    rw [cancel h.sym] at eq
    exact eq ▸ visible
  · intro vis
    exact ⟨fun x => applyV x ai, cancel h, cancel h.sym, vis⟩

private theorem forward {p pi q qi : Mat} (hp : Inverse p pi) (hq : Inverse q qi)
    (a b : V4) (m : Mat) (sel : Selected a b m) :
    Selected (applyV a p) (applyV b q) (change p q m) := by
  obtain ⟨g,l,r,h⟩ := sel
  refine ⟨fun y => applyV (g (applyV y pi)) (tr qi),?_,?_,?_⟩
  · intro x; dsimp only; rw [change_apply,cancel hp,l,cancel hq.transposed]
  · intro y; dsimp only; rw [change_apply,cancel hq.sym.transposed,r,cancel hp.sym]
  · dsimp only; rw [cancel hp,dot_apply,tr_tr,cancel hq]
    exact h

theorem selected_change {p pi q qi : Mat} (hp : Inverse p pi) (hq : Inverse q qi)
    (a b : V4) (m : Mat) : Selected (applyV a p) (applyV b q) (change p q m) ↔ Selected a b m := by
  refine ⟨fun h => ?_,forward hp hq a b m⟩
  have back := forward hp.sym hq.sym _ _ _ h
  rwa [cancel hp,cancel hq,change_cancel hp hq] at back

end Matmul4x4.Proofs.RankFrameMaps
