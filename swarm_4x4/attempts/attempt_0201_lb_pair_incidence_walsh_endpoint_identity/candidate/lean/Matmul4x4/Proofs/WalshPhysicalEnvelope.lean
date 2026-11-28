import Matmul4x4.Proofs.WalshMaskBounds

namespace Matmul4x4.Proofs.WalshPhysicalEnvelope
open Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency EndpointStarBudget
open GlobalEndpointBudget WalshEndpointIdentity WalshEnvelope WalshMaskBounds

/-- The complete semilinear orbits of the eight H6 representatives retained by
the native joint endpoint census in attempt 193. -/
def Six (mask : Nat) : Prop :=
  ∃ r ∈ ([430,486,754,1386,1506,1738,2476,2668] : List Nat),
    ∃ (a : F) (j : Fin 4), 0<a.val ∧ mask=moved r a j

theorem six_bound {mask : Nat} (hm : Six mask) : ceiling mask 0 30 2≤100 := by
  obtain ⟨r,mem,a,j,ha,rfl⟩ := hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with e|e|e|e|e|e|e|e <;> subst r
  · have h := bound430 a j ha; omega
  · have h := bound486 a j ha; omega
  · have h := bound754 a j ha; omega
  · have h := bound1386 a j ha; omega
  · have h := bound1506 a j ha; omega
  · have h := bound1738 a j ha; omega
  · have h := bound2476 a j ha; omega
  · exact bound2668 a j ha

variable [DecidableEq LinVec]

/-- With thirty leaves in one of the eight H6 spectra, the total over all fifteen
inverse-character test failures is at most 100 for the entire physical graph. -/
theorem thirty (ks : List LinVec) (rs : List Row) (nd : ks.Nodup) (mask : Nat) (hm : Six mask)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (cover : ∀ a∈rs,a.u∈ks ∧ a.v∈ks)
    (shape : ∀ k∈ks,(tags rs k).length≤2 ∨ (tags rs k).length=4)
    (sat : ∀ k∈ks,weight (tags rs k)=cap (tags rs k).length)
    (hs : ∀ f,(active rs f ks).length=base f+2*b2n (high mask f))
    (hq : sumList (fun k => quad (tags rs k)) ks=0)
    (leaves : (AllLeafFailures.leaves rs ks).length=30) : events ks rs≤100 := by
  have b := physical_ceiling ks rs nd mask 0 2 he cover shape sat hs hq
  rw [leaves] at b
  exact Nat.le_trans b (six_bound hm)

/-- One numerical envelope handles the H3 and H4 families as well. The H4
cardinality conclusion excludes the (37,48,0) profile with 22 nonzero leaves. -/
theorem four (ks : List LinVec) (rs : List Row) (nd : ks.Nodup) (a : F) (j : Fin 4) (ha : 0<a.val)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (cover : ∀ s∈rs,s.u∈ks ∧ s.v∈ks)
    (shape : ∀ k∈ks,(tags rs k).length≤2 ∨ (tags rs k).length=4)
    (sat : ∀ k∈ks,weight (tags rs k)=cap (tags rs k).length)
    (hs : ∀ f,(active rs f ks).length=base f+2*b2n (high (moved 624 a j) f))
    (hq : sumList (fun k => quad (tags rs k)) ks=0) :
    (AllLeafFailures.leaves rs ks).length≤21 ∧ ((AllLeafFailures.leaves rs ks).length=16 → events ks rs≤32) := by
  have ⟨fail,card⟩ := bound624 a j ha
  constructor
  · exact Nat.le_trans (eligible_leaves ks rs nd _ 0 he cover shape sat hs hq) card
  · intro len
    have b := physical_ceiling ks rs nd _ 0 2 he cover shape sat hs hq
    rw [len] at b; exact Nat.le_trans b fail

theorem three (ks : List LinVec) (rs : List Row) (nd : ks.Nodup) (a : F) (j : Fin 4) (ha : 0<a.val)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (cover : ∀ s∈rs,s.u∈ks ∧ s.v∈ks)
    (shape : ∀ k∈ks,(tags rs k).length≤2 ∨ (tags rs k).length=4)
    (sat : ∀ k∈ks,weight (tags rs k)=cap (tags rs k).length)
    (hs : ∀ f,(active rs f ks).length=base f+2*b2n (high (moved 112 a j) f))
    (hq : sumList (fun k => quad (tags rs k)) ks=2)
    (leaves : (AllLeafFailures.leaves rs ks).length=12) : events ks rs≤24 := by
  have b := physical_ceiling ks rs nd _ 2 2 he cover shape sat hs hq
  rw [leaves] at b; exact Nat.le_trans b (bound112 a j ha)

end Matmul4x4.Proofs.WalshPhysicalEnvelope
