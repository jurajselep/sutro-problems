import Matmul4x4.Proofs.MajorLeafCensus
import Matmul4x4.Proofs.MajorLeafWeights

namespace Matmul4x4.Proofs.DevMajorCuts
open MajorLeafTables MajorLeafCatalogue MajorLeafWeights MajorLeafCensus CharacterRows Pigeonhole
abbrev F := Fin 16
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Cut characters are nonzero and annihilate every compatible nonzero leaf tag. -/
def Annihilates (m : Major) (q : Nat) : Prop := ∀ f : F, q.testBit f.val = true →
    0<f.val ∧ ∀ t : F, (tags m).testBit t.val = true → charBit f t = false

def Annihilator (m : Major) : Prop := ∃ f : F, 0<f.val ∧
  ∀ t : F, (tags m).testBit t.val = true → charBit f t = false

def WeightedCut (m : Major) (q : Nat) : Prop := pop q=10 ∧
  (∀ t : F, (tags m).testBit t.val = true → pop (q &&& seen t) ≤ 4) ∧
  ∀ t u : F, pop (q &&& (seen t ||| seen u)) ≤ 9

private theorem selector_zero (m : Major) (h0 : has m 0 = false) : m.q0.val%2=0 := by
  change m.q0.val.testBit 0 = false at h0
  rw [Nat.testBit_zero] at h0
  simp only [decide_eq_false_iff_not] at h0
  omega

private theorem has_word (m : Major) (ha : 0 < pop (orthogonal (tags m))) : Annihilator m := by
  let q := orthogonal (tags m)
  have pos : 0 < pop q := ha
  by_cases h : ∃ f : F, q.testBit f.val = true
  · obtain ⟨f,hf⟩ := h
    exact ⟨f,orthogonal_spec _ _ hf⟩
  · have hz (f : F) : q.testBit f.val = false := Bool.eq_false_iff.mpr (fun hf => h ⟨f,hf⟩)
    rw [pop_spec] at pos
    simp [hz,sumList_const] at pos

private theorem full_word (q : Nat) (h0 : q.testBit 0=false) (hp : pop q=15)
    (f : F) (hf : 0<f.val) : q.testBit f.val=true := by
  by_cases hit : q.testBit f.val=true
  · exact hit
  · have hr : ∀ t : F, 0<t.val → sumList (fun i : F => if i=0 ∨ i=t then 0 else 1) points = 14 := by decide
    have bound := sumList_le (fun t : F => (q.testBit t.val).toNat)
      (fun i : F => if i=0 ∨ i=f then 0 else 1) points (by
        intro t _
        by_cases h : t=0 ∨ t=f
        · rcases h with h|h <;> subst t
          · change (q.testBit 0).toNat ≤ _; simp [h0]
          · simp [Bool.eq_false_iff.mpr hit]
        · simp [h]; cases q.testBit t.val <;> decide)
    rw [←pop_spec,hr f hf] at bound
    omega

private theorem orth_zero (ts : Nat) : (orthogonal ts).testBit 0 = false := by
  cases h : (orthogonal ts).testBit 0 with
  | false => rfl
  | true => have q := (orthogonal_spec ts (0 : F) h).1; contradiction

private theorem seven_control : pop 254 = 7 ∧ (∀ t : F, pop (254 &&& seen t) ≤ 4) ∧
    ∀ f : F, (254:Nat).testBit f.val = true → 0<f.val := by decide

/-- With two major characters, seven annihilating characters can be chosen so
that an arbitrary leaf tag can account for at most four of them. -/
theorem two_cut (checked : ∀ m, census m=true) (m : Major) (h0 : has m 0=false) (h : size m=2) :
    ∃ q : Nat, pop q=7 ∧ Annihilates m q ∧ ∀ t : F, pop (q &&& seen t) ≤ 4 := by
  have cert := checked m
  simp [census,selector_zero m h0,h] at cert
  let q := orthogonal (tags m)
  have hsize : pop q=7 ∨ pop q=15 := cert.1
  rcases hsize with hs|hs
  · refine ⟨q,hs,orthogonal_spec _,?_⟩
    intro t
    have nz : pop (orthogonal (tags m)) ≠ 0 := by change pop q ≠ 0; omega
    have rest := cert.2
    simp [nz] at rest
    have bound := rest t (all_points t)
    change 2*pop (q &&& seen t) ≤ pop q+1 at bound
    omega
  · refine ⟨254,seven_control.1,?_,seven_control.2.1⟩
    intro f hf
    exact orthogonal_spec _ _ (full_word q (orth_zero _) hs f (seven_control.2.2 f hf))

/-- With three major characters there is a nonzero annihilator. -/
theorem three_cut (checked : ∀ m, census m=true) (m : Major) (h0 : has m 0=false) (h : size m=3) : Annihilator m := by
  have cert := checked m
  simp [census,selector_zero m h0,h] at cert
  apply has_word
  rcases cert.1 with (a|a)|a <;> omega

/-- For a full-span four-major set exactly five tags are eligible. The ten
characters seeing exactly two of those tags yield caps 4 per eligible leaf
and 9 per arbitrary pair of incident tags. -/
theorem four_cut (checked : ∀ m, census m=true) (m : Major) (h0 : has m 0=false) (h : size m=4) :
    Annihilator m ∨ (pop (tags m)=5 ∧ WeightedCut m (weighted (tags m))) := by
  have cert := checked m
  simp [census,selector_zero m h0,h] at cert
  by_cases ha : pop (orthogonal (tags m)) = 0
  · right
    have r := cert.2
    simp [ha] at r
    exact ⟨r.1.1.1,r.1.1.2,fun t ht => by simpa [ht] using r.1.2 t (all_points t),fun t u => r.2 t (all_points t) u (all_points u)⟩
  · exact Or.inl (has_word m (by omega))

/-- The weighted four-major case gives the aggregate bound on the physical
numbers of degree-one and degree-two vertices, allowing zero-tag leaves. -/
theorem four_rank (checked : ∀ m, census m=true) (m : Major) (h0 : has m 0=false) (h : size m=4) (ha : ¬Annihilator m)
    (leaves : List F) (pairs : List (F×F))
    (eligible : ∀ t ∈ leaves, t=0 ∨ (tags m).testBit t.val = true)
    (rank : ∀ f : F, (weighted (tags m)).testBit f.val = true →
      32 ≤ sumList (leafAt f) leaves + sumList (pairAt f) pairs) :
    320 ≤ 4*leaves.length + 9*pairs.length := by
  rcases four_cut checked m h0 h with dead|⟨_,k,x,y⟩
  · contradiction
  · have res := weighted_count (weighted (tags m)) leaves pairs rank (fun t ht => by
      rcases eligible t ht with eq|good
      · subst t
        have zero : seen 0 = 0 := by decide
        simp [zero,show pop 0=0 by decide]
      · exact x t good) y
    rw [k] at res
    exact res

end Matmul4x4.Proofs.DevMajorCuts
