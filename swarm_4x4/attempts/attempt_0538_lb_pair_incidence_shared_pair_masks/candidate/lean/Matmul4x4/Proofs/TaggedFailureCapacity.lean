import Matmul4x4.Proofs.TaggedFailurePairs

namespace Matmul4x4.Proofs.TaggedFailureCapacity
open TaggedFailurePairs MajorLeafTables MajorLeafCatalogue InversePairingCharacter Pigeonhole
abbrev F := Fin 16

private def contained (s : F → Bool) (pool : Nat) : Bool :=
  points.all fun f => !pool.testBit f.val || s f

/-- Each triple wholly contained in the selected characters needs one failure
from those characters, and the triples for one leaf are disjoint. -/
def required (m : Major) (s : F → Bool) (tk : F × F) : Nat :=
  let q := nearCut m
  if eligibleCap m < visible q tk.1 then
    (contained s (leftSide q tk.1)).toNat + (contained s (rightSide q tk.1)).toNat
  else 0

def selectedFailures (s : F → Bool) (tk : F × F) (f : F) : Nat :=
  (s f && failed tk.1 tk.2 f).toNat

private theorem hit (q pool : Nat) (tk : F × F) (h : failureMask q tk.1 tk.2 &&& pool ≠ 0) :
    ∃ f : F, pool.testBit f.val = true ∧ failed tk.1 tk.2 f = true := by
  let n := failureMask q tk.1 tk.2 &&& pool
  have hseen : ∀ t : F, seen t < 65536 := by decide
  have hn : n < 65536 := calc
    n ≤ failureMask q tk.1 tk.2 := Nat.and_le_left
    _ ≤ q &&& seen tk.1 := Nat.and_le_left
    _ ≤ seen tk.1 := Nat.and_le_right
    _ < 65536 := hseen _
  let f : F := ⟨n.log2, (Nat.log2_lt h).mpr hn⟩
  have hw := Nat.testBit_log2 h
  change (failureMask q tk.1 tk.2 &&& pool).testBit f.val = true at hw
  rw [Nat.testBit_and, failureMask_spec] at hw
  simp only [Bool.and_eq_true] at hw
  exact ⟨f, hw.2, hw.1.2⟩

private theorem selected_hit (s : F → Bool) (pool : Nat) (tk : F × F) (f : F)
    (containedIn : contained s pool = true)
    (member : pool.testBit f.val = true) (miss : failed tk.1 tk.2 f = true) :
    selectedFailures s tk f = 1 := by
  have hs := List.all_eq_true.mp containedIn f (all_points f)
  simp only [member, Bool.not_true, Bool.false_or] at hs
  simp [selectedFailures, hs, miss]

private theorem one_point : ∀ f : F,
    sumList (fun i : F => (i == f).toNat) points = 1 := by decide

private theorem two_points : ∀ f g : F, f ≠ g →
    sumList (fun i : F => (i == f || i == g).toNat) points = 2 := by decide +kernel

private theorem one_le (weight : F → Nat) (f : F) (pos : weight f = 1) :
    1 ≤ sumList weight points := by
  rw [←one_point f]
  apply sumList_le
  intro i _
  by_cases hi : i = f
  · simp [hi, pos]
  · rw [show (i == f) = false by simpa using hi]
    exact Nat.zero_le _

private theorem two_le (weight : F → Nat) (f g : F) (hne : f ≠ g)
    (posf : weight f = 1) (posg : weight g = 1) : 2 ≤ sumList weight points := by
  rw [←two_points f g hne]
  apply sumList_le
  intro i _
  by_cases hi : i = f
  · simp [hi, posf]
  · by_cases hj : i = g
    · simp [hj, posg]
    · rw [show (i == f) = false by simpa using hi, show (i == g) = false by simpa using hj]
      exact Nat.zero_le _

theorem required_le (m : Major) (h0 : has m 0 = false) (h4 : size m = 4)
    (s : F → Bool) (tk : F × F) :
    required m s tk ≤ sumList (selectedFailures s tk) points := by
  unfold required
  dsimp only
  split
  next over =>
    obtain ⟨_, _, _, disjoint, _, hits, _⟩ := excess_cross_pairs m h0 h4 tk.1 over
    obtain ⟨left, right⟩ := hits tk.2
    obtain ⟨f, hf, mf⟩ := hit _ _ tk left
    obtain ⟨g, hg, mg⟩ := hit _ _ tk right
    have hne : f ≠ g := by
      intro equal
      subst g
      have h := congrArg (fun n : Nat => n.testBit f.val) disjoint
      simp [Nat.testBit_and, hf, hg] at h
    cases hl : contained s (leftSide (nearCut m) tk.1) <;>
      cases hr : contained s (rightSide (nearCut m) tk.1)
    · exact Nat.zero_le _
    · exact one_le _ g (selected_hit _ _ _ _ hr hg mg)
    · exact one_le _ f (selected_hit _ _ _ _ hl hf mf)
    · exact two_le _ f g hne (selected_hit _ _ _ _ hl hf mf) (selected_hit _ _ _ _ hr hg mg)
  next => exact Nat.zero_le _

/-- For every subset of characters, all the tag-specific triples it contains
must fit within its total physical failure capacity. -/
theorem subset_budget (m : Major) (h0 : has m 0 = false) (h4 : size m = 4)
    (leaves : List (F × F)) (s : F → Bool) (capacity : F → Nat)
    (bounded : ∀ f : F, sumList (fun tk => (failed tk.1 tk.2 f).toNat) leaves ≤ capacity f) :
    sumList (required m s) leaves ≤
      sumList (fun f => if s f then capacity f else 0) points := by
  have step := sumList_le (required m s) (fun tk => sumList (selectedFailures s tk) points)
    leaves (fun tk _ => required_le m h0 h4 s tk)
  have swap (xs : List (F × F)) :
      sumList (fun tk => sumList (selectedFailures s tk) points) xs =
      sumList (fun f => sumList (fun tk => selectedFailures s tk f) xs) points := by
    induction xs with
    | nil => simp [sumList_const]
    | cons tk xs ih => simp only [sumList_cons, ih, sumList_add]
  rw [swap] at step
  refine Nat.le_trans step (sumList_le _ _ points ?_)
  intro f _
  cases hs : s f
  · simp [selectedFailures, hs, sumList_const]
  · simpa [selectedFailures, hs] using bounded f

end Matmul4x4.Proofs.TaggedFailureCapacity
