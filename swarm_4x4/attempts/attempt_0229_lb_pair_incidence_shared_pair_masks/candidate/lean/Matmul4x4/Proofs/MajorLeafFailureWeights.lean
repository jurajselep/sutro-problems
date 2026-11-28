import Matmul4x4.Proofs.MajorLeafCuts

namespace Matmul4x4.Proofs.MajorLeafFailureWeights
open MajorLeafTables MajorLeafCatalogue MajorLeafWeights MajorLeafCensus MajorLeafCuts
open InversePairingCharacter CharacterRows Pigeonhole
abbrev F := Fin 16

private def knownCut (q : Nat) : Bool := q == 27388 || q == 55154 || q == 48526

private def cutCheck (m : Major) : Bool :=
  if m.q0.val % 2 != 0 || size m != 4 then true else
  let ts := tags m
  let q := weighted ts
  pop (orthogonal ts) != 0 ||
    (knownCut q && points.all (fun f => !q.testBit f.val || !has m f))

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

/-- Partial popcounts avoid visiting completions that cannot have four majors. -/
private def suffixes (n : Nat) : List F := points.filter (fun a => pop4 a.val ≤ n)
private def page (a : F) : Bool := (suffixes (4-pop4 a.val)).all fun b =>
  (suffixes (4-pop4 a.val-pop4 b.val)).all fun c =>
    (points.filter (fun d => pop4 d.val = 4-pop4 a.val-pop4 b.val-pop4 c.val)).all fun d =>
      cutCheck ⟨a,b,c,d⟩

private theorem pages : points.all page = true := by decide +kernel

private theorem checked (m : Major) (h : size m = 4) : cutCheck m = true := by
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

/-- Number of failures of one fixed leaf on the selected character cut. -/
def cutFailures (q : Nat) (t l : F) : Nat :=
  sumList (fun f : F => (q.testBit f.val && failed t l f).toNat) points

private theorem three_cuts :
    (∀ t l : F, pop (27388 &&& seen t) ≤ 4 + cutFailures 27388 t l) ∧
    (∀ t l : F, pop (55154 &&& seen t) ≤ 4 + cutFailures 55154 t l) ∧
    (∀ t l : F, pop (48526 &&& seen t) ≤ 4 + cutFailures 48526 t l) := by decide +kernel

/-- On a full-span four-major set, the exactly-two cut excludes all major
characters, and every leaf exceeding four incidences pays for them in failures
on this very cut. The functional is arbitrary and fixed across characters. -/
theorem leaf_failure_charge (m : Major) (h0 : has m 0 = false) (h : size m = 4)
    (ha : ¬ Annihilator m) :
    let q := weighted (tags m)
    (∀ f : F, q.testBit f.val = true → has m f = false) ∧
    (∀ t l : F, pop (q &&& seen t) ≤ 4 + cutFailures q t l) := by
  let q := weighted (tags m)
  have zero : m.q0.val % 2 = 0 := by
    change m.q0.val.testBit 0 = false at h0
    rw [Nat.testBit_zero] at h0
    simp only [decide_eq_false_iff_not] at h0
    omega
  have orth : pop (orthogonal (tags m)) = 0 := by
    have off (f : F) : (orthogonal (tags m)).testBit f.val = false := by
      apply Bool.eq_false_iff.mpr
      intro hf
      exact ha ⟨f,orthogonal_spec _ _ hf⟩
    simp [pop_spec,off,sumList_const]
  have cert := checked m h
  simp only [cutCheck,zero,h,orth,bne_self_eq_false,Bool.false_or,Bool.false_eq_true,ite_false,Bool.and_eq_true] at cert
  obtain ⟨hc,hd⟩ := cert
  refine ⟨fun f hf => ?_,?_⟩
  · simpa [show (weighted (tags m)).testBit f.val = true from hf] using
      List.all_eq_true.mp hd f (all_points f)
  · change knownCut q = true at hc
    change ∀ t l : F, pop (q &&& seen t) ≤ 4 + cutFailures q t l
    simp only [knownCut,Bool.or_eq_true,beq_iff_eq] at hc
    rcases hc with (e|e)|e
    · rw [e]; exact three_cuts.1
    · rw [e]; exact three_cuts.2.1
    · rw [e]; exact three_cuts.2.2

#print axioms leaf_failure_charge
end Matmul4x4.Proofs.MajorLeafFailureWeights
