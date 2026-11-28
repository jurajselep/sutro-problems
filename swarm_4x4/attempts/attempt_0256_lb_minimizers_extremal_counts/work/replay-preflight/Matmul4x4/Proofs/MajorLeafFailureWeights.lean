import Matmul4x4.Proofs.MajorLeafCuts

namespace Matmul4x4.Proofs.MajorLeafFailureWeights
open MajorLeafTables MajorLeafCatalogue MajorLeafWeights MajorLeafCensus MajorLeafCuts
open InversePairingCharacter CharacterRows Pigeonhole
abbrev F := Fin 16

private def knownCut (q : Nat) : Bool := q == 27388 || q == 55154 || q == 48526

private def fourCheck (m : Major) : Bool :=
  if m.q0.val % 2 != 0 || size m != 4 then true else
  let ts := tags m
  let q := weighted ts
  pop (orthogonal ts) != 0 ||
    (knownCut q && points.all (fun f => !q.testBit f.val || !has m f))

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

/-- Partial popcounts avoid visiting completions that cannot have four majors. -/
private def suffixes (n : Nat) : List F := points.filter (fun a => pop4 a.val ≤ n)
private def page (n : Nat) (check : Major → Bool) (a : F) : Bool :=
  (suffixes (n-pop4 a.val)).all fun b =>
    (suffixes (n-pop4 a.val-pop4 b.val)).all fun c =>
    (points.filter (fun d => pop4 d.val = n-pop4 a.val-pop4 b.val-pop4 c.val)).all fun d =>
      check ⟨a,b,c,d⟩

private theorem checked (n : Nat) (check : Major → Bool)
    (pages : points.all (page n check) = true) (m : Major) (h : size m = n) : check m = true := by
  obtain ⟨a,b,c,d⟩ := m
  change pop4 a.val + pop4 b.val + pop4 c.val + pop4 d.val = n at h
  have ha := List.all_eq_true.mp pages a (all_points a)
  have hb : b ∈ suffixes (n-pop4 a.val) :=
    List.mem_filter.mpr ⟨all_points b, decide_eq_true (by omega)⟩
  have hc : c ∈ suffixes (n-pop4 a.val-pop4 b.val) :=
    List.mem_filter.mpr ⟨all_points c, decide_eq_true (by omega)⟩
  have hd : d ∈ points.filter (fun j => pop4 j.val = n-pop4 a.val-pop4 b.val-pop4 c.val) :=
    List.mem_filter.mpr ⟨all_points d, decide_eq_true (by omega)⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ha b hb) c hc) d hd

private theorem fourPages : points.all (page 4 fourCheck) = true := by decide +kernel

/-- Number of failures of one fixed leaf on the selected character cut. -/
def cutFailures (q : Nat) (t l : F) : Nat :=
  sumList (fun f : F => (q.testBit f.val && failed t l f).toNat) points

private theorem leaf_caps :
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
  have cert := checked 4 fourCheck fourPages m h
  simp only [fourCheck,zero,h,orth,bne_self_eq_false,Bool.false_or,Bool.false_eq_true,ite_false,Bool.and_eq_true] at cert
  obtain ⟨hc,hd⟩ := cert
  refine ⟨fun f hf => ?_,?_⟩
  · simpa [show (weighted (tags m)).testBit f.val = true from hf] using
      List.all_eq_true.mp hd f (all_points f)
  · change knownCut q = true at hc
    change ∀ t l : F, pop (q &&& seen t) ≤ 4 + cutFailures q t l
    simp only [knownCut,Bool.or_eq_true,beq_iff_eq] at hc
    rcases hc with (e|e)|e
    · rw [e]; exact leaf_caps.1
    · rw [e]; exact leaf_caps.2.1
    · rw [e]; exact leaf_caps.2.2

private def cuts : List Nat := [27388,55154,48526]

private def disjointCut (m : Major) (q : Nat) : Bool :=
  points.all (fun f => !q.testBit f.val || !has m f)

private def threeCheck (m : Major) : Bool :=
  m.q0.val % 2 != 0 || pop (orthogonal (tags m)) != 1 || cuts.any (disjointCut m)

private theorem threePages : points.all (page 3 threeCheck) = true := by decide +kernel

private theorem cut_params : ∀ q ∈ cuts,
    pop q = 10 ∧ (∀ f : F, q.testBit f.val=true → 0<f.val) ∧
    (∀ t u : F, pop (q &&& (seen t ||| seen u)) ≤ 9) := by
  intro q h
  simp [cuts] at h
  rcases h with e|e|e <;> subst q <;> decide +kernel

/-- A three-major mask with just one annihilator is disjoint from one of the
three fixed ten-character cuts. Its leaves pay the same local failure charge. -/
theorem three_singleton_cut (m : Major) (h0 : has m 0=false)
    (h3 : size m=3) (ha : pop (orthogonal (tags m))=1) :
    ∃ q : Nat, pop q=10 ∧ (∀ f : F, q.testBit f.val=true → 0<f.val) ∧
      (∀ f : F, q.testBit f.val=true → has m f=false) ∧
      (∀ t l : F, pop (q &&& seen t) ≤ 4 + cutFailures q t l) ∧
      (∀ t u : F, pop (q &&& (seen t ||| seen u)) ≤ 9) := by
  have zero : m.q0.val % 2 = 0 := by
    change m.q0.val.testBit 0 = false at h0
    rw [Nat.testBit_zero] at h0
    simp only [decide_eq_false_iff_not] at h0
    omega
  have cert := checked 3 threeCheck threePages m h3
  have existsCut : cuts.any (disjointCut m) = true := by simpa [threeCheck,zero,ha] using cert
  obtain ⟨q,hq,disjoint⟩ := List.any_eq_true.mp existsCut
  obtain ⟨n,pos,pair⟩ := cut_params q hq
  refine ⟨q,n,pos,fun f hit => ?_,?_,pair⟩
  · simpa [hit] using List.all_eq_true.mp disjoint f (all_points f)
  · simp [cuts] at hq
    rcases hq with e|e|e
    · rw [e]; exact leaf_caps.1
    · rw [e]; exact leaf_caps.2.1
    · rw [e]; exact leaf_caps.2.2

end Matmul4x4.Proofs.MajorLeafFailureWeights
