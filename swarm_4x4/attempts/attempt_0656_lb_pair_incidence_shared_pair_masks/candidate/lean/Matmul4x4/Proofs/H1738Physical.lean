import Matmul4x4.Proofs.PhysicalPointLines
import Matmul4x4.Proofs.PhysicalFrontierCuts

namespace Matmul4x4.Proofs.H1738Physical
open Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency
open EndpointStarBudget GlobalEndpointBudget MatchingEndpoints
open DirectionInventory (floor1738 total)

private theorem local_ceiling (ts : List F) : weight ts ≤ 4 + 4 * ts.length := by
  have h := weight_le ts
  rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,rest⟩⟩⟩⟩ <;>
    simp only [List.length_nil,List.length_cons,cap] at h ⊢ <;> omega

private theorem local_shape (ts : List F) (eq : weight ts = 4 + 4 * ts.length) :
    (∃ a : F, a ≠ 0 ∧ ts = [a]) ∨
    (∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ ts = [a,b]) := by
  have h := weight_le ts
  rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,rest⟩⟩⟩⟩
  · simp [weight,b2n,sumList_const] at eq
  · left
    refine ⟨a, ?_, rfl⟩
    intro z
    subst a
    exact (show weight [0] ≠ 4 + 4 * ([0] : List F).length by decide) eq
  · have independent : ∀ a b : F, weight [a,b] = 12 → a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
      decide +kernel
    exact Or.inr ⟨a,b,(independent a b eq).1,(independent a b eq).2.1,
      (independent a b eq).2.2,rfl⟩
  all_goals simp only [List.length_nil,List.length_cons,cap] at h eq; omega

variable [DecidableEq LinVec]

/-- A tight sum of selector lower bounds forces both pointwise spectra and
independence at every physical star. This also applies to profiles with near selectors. -/
theorem saturation (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks)
    (floor : F → Nat) (lower : ∀ f, floor f ≤ (active rs f ks).length)
    (tight : total floor = 4 * ks.length + 8 * rs.length) :
    (∀ f, (active rs f ks).length = floor f) ∧
    (∀ k ∈ ks, (∃ a : F, a ≠ 0 ∧ tags rs k = [a]) ∨
      (∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ tags rs k = [a,b])) := by
  let high := fun k => 4 + 4 * (tags rs k).length
  let localWeight := fun k => weight (tags rs k)
  let size := fun f => (active rs f ks).length
  have scale (xs : List LinVec) :
      sumList (fun k => 4 * (tags rs k).length) xs =
      4 * sumList (fun k => (tags rs k).length) xs := by
    induction xs <;> simp [sumList,Nat.mul_add, *]
  have ceiling : sumList high ks = total floor := by
    rw [tight]
    simp only [high,sumList_add,sumList_const,scale,degree_total ks rs nd cover]
    omega
  have lo := sumList_le floor size (finList 16) (fun f _ => lower f)
  have count := incidence_total ks rs nd
  have hi := sumList_le localWeight high ks (fun k _ => local_ceiling (tags rs k))
  change total floor ≤ sumList size (finList 16) at lo
  change sumList size (finList 16) = sumList localWeight ks at count
  have sumEq : sumList size (finList 16) = total floor := by omega
  constructor
  · intro f
    exact (point_eq (finList 16) floor size (fun f _ => lower f)
      (by rw [sumEq]; exact Nat.le_refl _) f (mem_finList f)).symm
  · intro k hk
    apply local_shape
    exact point_eq ks localWeight high (fun j _ => local_ceiling (tags rs j))
      (by omega) k hk

def ordinary (f : F) : Bool := (f != 0) && !(1738 : Nat).testBit f.val

def singletonOK (a : Label) : Prop :=
  a.1 ≠ 0 ∧ ∀ f : F, ordinary f = true → bit f a = visible f a

def pairOK (a b : Label) : Prop :=
  a.1 ≠ 0 ∧ b.1 ≠ 0 ∧ a.1 ≠ b.1 ∧
    ∀ f : F, ordinary f = true →
      bxor (bit f a) (bit f b) = (visible f a || visible f b)

structure Stars (rs : List Row) (ks : List LinVec) : Prop where
  spectrum : ∀ f, (active rs f ks).length = floor1738 f
  options : ∀ k ∈ ks, (∃ a, singletonOK a ∧ ends rs k = [a]) ∨
    (∃ a b, pairOK a b ∧ ends rs k = [a,b])

/-- On the actual product graph, a lower bound of 34 for the six named
selectors forces the exact H1738 spectrum and admissible physical labels. -/
theorem stars (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks)
    (forms : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (products : rs.length = 36) (directions : ks.length = 51)
    (major : ∀ f : F, (1738 : Nat).testBit f.val = true → 34 ≤ (active rs f ks).length) :
    Stars rs ks := by
  have lower (f : F) : floor1738 f ≤ (active rs f ks).length := by
    by_cases z : f.val = 0
    · simp [floor1738,z]
    cases h : (1738 : Nat).testBit f.val
    · simp only [floor1738,z,ite_false,h,b2n]
      obtain ⟨_, ab, ba⟩ := f16Mat_invertible f (Nat.pos_of_ne_zero z)
      apply invertible_mat4_imDim_32 ab ba
      intro i
      rw [← forms]
      exact InverseLeaf.selected_iota _ _ _ (active_cover rs f ks cover) i
    · exact (by simpa [floor1738,z,h,b2n] using major f h)
  obtain ⟨spectrum, shape⟩ := saturation rs ks nd cover floor1738 lower
    (by rw [products,directions]; decide)
  refine ⟨spectrum, ?_⟩
  intro k hk
  have laws (f : F) (hf : ordinary f = true) :
      parity (ends rs k) (bit f) = (ends rs k).any (visible f) := by
    have off : (1738 : Nat).testBit f.val = false := by
      cases e : (1738 : Nat).testBit f.val <;> simp_all [ordinary]
    have nz : f.val ≠ 0 := fun e => by
      have same : f = 0 := Fin.ext e
      simp [same, ordinary] at hf
    exact local_match rs ks nd cover forms f (Nat.pos_of_ne_zero nz)
      (by rw [spectrum]; simp [floor1738,nz,off,b2n]) k hk
  have tagsEq := tags_eq rs k
  rcases shape k hk with ⟨a,ha,h⟩ | ⟨a,b,ha,hb,hab,h⟩
  · rw [h] at tagsEq
    rcases e : ends rs k with _ | ⟨l, _ | ⟨m,rest⟩⟩
    · simp [e] at tagsEq
    · have eq : l.1 = a := by simpa [e] using tagsEq
      exact Or.inl ⟨l,⟨by rw [eq]; exact ha,fun f hf => by simpa [e,parity,bxor_false] using laws f hf⟩,rfl⟩
    · simp [e] at tagsEq
  · rw [h] at tagsEq
    rcases e : ends rs k with _ | ⟨l, _ | ⟨m, _ | ⟨n,rest⟩⟩⟩
    · simp [e] at tagsEq
    · simp [e] at tagsEq
    · have eq : l.1 = a ∧ m.1 = b := by simpa [e] using tagsEq
      refine Or.inr ⟨l,m,⟨?_,?_,?_,fun f hf => ?_⟩,rfl⟩
      · rw [eq.1]; exact ha
      · rw [eq.2]; exact hb
      · rw [eq.1,eq.2]; exact hab
      · simpa [e,parity,bxor_false] using laws f hf
    · simp [e] at tagsEq

#print axioms saturation
#print axioms stars
end Matmul4x4.Proofs.H1738Physical
