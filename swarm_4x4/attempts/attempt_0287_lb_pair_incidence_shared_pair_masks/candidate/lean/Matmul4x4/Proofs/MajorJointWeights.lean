import Matmul4x4.Proofs.MajorLeafCuts

namespace Matmul4x4.Proofs.MajorJointWeights
open MajorLeafTables MajorLeafCatalogue MajorLeafWeights MajorLeafCensus
open CharacterRows InversePairingCharacter Pigeonhole
abbrev F := Fin 16

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

/-- The two cuts count characters seeing exactly two and zero eligible tags,
respectively. The zero-visibility cut counts only nonzero characters. -/
def price (q a mask : Nat) : Nat := pop (q &&& mask) + 2 * pop (a &&& mask)

def leafCap (q a : Nat) := if pop a = 7 then 0 else if pop q = 12 then 8 else 4

def failureRate (a : Nat) :=
  if pop a = 7 then 8 else if pop a = 3 then 2 else 1

def pairCap (q a : Nat) :=
  if pop a = 7 then 12 else if pop q = 12 then 15 else if pop a = 1 then 7 else 9

def outsideFailures (m : Major) (t l : F) : Nat :=
  sumList (fun f : F => ((!has m f) && failed t l f).toNat) points

private def check (m : Major) : Bool :=
  if m.q0.val % 2 != 0 then true else
  let ts := tags m
  let q := weighted ts
  let a := orthogonal ts
  points.all (fun t =>
    (if pop a = 0 then
      points.all (fun l => price q a (seen t) ≤ leafCap q a + outsideFailures m t l)
    else
      decide (price q a (seen t) ≤ leafCap q a +
        if t = 0 ∨ ts.testBit t.val = true then 0 else failureRate a)) &&
    points.all (fun u => price q a (seen t ||| seen u) ≤ pairCap q a))

private def suffixes (n : Nat) : List F := points.filter (fun a => pop4 a.val ≤ n)
private def page (a : F) : Bool := (suffixes (4-pop4 a.val)).all fun b =>
  (suffixes (4-pop4 a.val-pop4 b.val)).all fun c =>
    (points.filter (fun d => pop4 d.val = 4-pop4 a.val-pop4 b.val-pop4 c.val)).all fun d =>
      check ⟨a,b,c,d⟩

private theorem pages : points.all page = true := by decide +kernel

private theorem checked (m : Major) (h : size m = 4) : check m = true := by
  obtain ⟨a,b,c,d⟩ := m
  change pop4 a.val + pop4 b.val + pop4 c.val + pop4 d.val = 4 at h
  have ha := List.all_eq_true.mp pages a (all_points a)
  have hb : b ∈ suffixes (4-pop4 a.val) :=
    List.mem_filter.mpr ⟨all_points b, decide_eq_true (by omega)⟩
  have hc : c ∈ suffixes (4-pop4 a.val-pop4 b.val) :=
    List.mem_filter.mpr ⟨all_points c, decide_eq_true (by omega)⟩
  have hd : d ∈ points.filter (fun j => pop4 j.val = 4-pop4 a.val-pop4 b.val-pop4 c.val) :=
    List.mem_filter.mpr ⟨all_points d, decide_eq_true (by omega)⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ha b hb) c hc) d hd

private theorem positive_charge (m : Major) (t l : F)
    (ht : 0 < t.val) (bad : (tags m).testBit t.val ≠ true) :
    1 ≤ outsideFailures m t l := by
  have existsFailure : ∃ f : F, (!has m f) && failed t l f = true := by
    by_contra! no
    apply bad
    apply (eligible_iff m t).2
    refine ⟨ht,l,fun f hf => ?_⟩
    specialize no f
    simpa [hf] using no
  obtain ⟨f,hf⟩ := existsFailure
  have compare := sumList_le
    (fun x : F => if x = f then 1 else 0)
    (fun x : F => ((!has m x) && failed t l x).toNat) points (by
      intro x _
      by_cases e : x = f
      · subst x; simp [hf]
      · simp [e])
  have one : ∀ f : F, sumList (fun x : F => if x = f then 1 else 0) points = 1 := by decide
  simpa only [one] using compare

/-- For each four-major set and each fixed inverse functional, a leaf satisfies
the joint weighted ceiling. Every pair of incident tags satisfies its own
ceiling, regardless of the two tags' eligibility. -/
theorem joint_caps (m : Major) (zero : has m 0 = false) (four : size m = 4) :
    let q := weighted (tags m)
    let a := orthogonal (tags m)
    (∀ t l : F, price q a (seen t) ≤ leafCap q a + failureRate a * outsideFailures m t l) ∧
    (∀ t u : F, price q a (seen t ||| seen u) ≤ pairCap q a) := by
  let ts := tags m
  let q := weighted ts
  let a := orthogonal ts
  have low : m.q0.val % 2 = 0 := by
    change m.q0.val.testBit 0 = false at zero
    rw [Nat.testBit_zero] at zero
    simp only [decide_eq_false_iff_not] at zero
    omega
  have cert := checked m four
  simp only [check,low,bne_self_eq_false,Bool.false_eq_true,ite_false] at cert
  have atTag (t : F) := Bool.and_eq_true.mp (List.all_eq_true.mp cert t (all_points t))
  refine ⟨fun t l => ?_,fun t u => of_decide_eq_true (List.all_eq_true.mp (atTag t).2 u (all_points u))⟩
  have leaf := (atTag t).1
  change (if pop a = 0 then points.all _ else decide _) = true at leaf
  by_cases ha : pop a = 0
  · rw [if_pos ha] at leaf
    simpa only [failureRate,ha,show (0:Nat) ≠ 7 by decide,show (0:Nat) ≠ 3 by decide,
      if_false,Nat.one_mul] using
        (of_decide_eq_true (List.all_eq_true.mp leaf l (all_points l)) :
          price q a (seen t) ≤ leafCap q a + outsideFailures m t l)
  · rw [if_neg ha] at leaf
    have bound : price q a (seen t) ≤ leafCap q a +
        if t = 0 ∨ ts.testBit t.val = true then 0 else failureRate a := of_decide_eq_true leaf
    by_cases ht : t = 0 ∨ ts.testBit t.val = true
    · simp only [if_pos ht] at bound
      exact bound.trans (Nat.add_le_add_left (Nat.zero_le _) _)
    · rw [if_neg ht] at bound
      have pos := positive_charge m t l (by
        have hn : t.val ≠ 0 := fun e => ht (Or.inl (Fin.ext e))
        omega) (fun e => ht (Or.inr e))
      exact bound.trans (Nat.add_le_add_left
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (failureRate a) pos) _)

#print axioms joint_caps
end Matmul4x4.Proofs.MajorJointWeights
