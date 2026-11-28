import Matmul4x4.Proofs.LoomisWhitney

namespace Matmul4x4.Proofs.AnchoredCutForms

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.LoomisWhitney Classical

private theorem step_hybrid_address {S : Nat} {written : List Nat} {m : Mem}
    {srcs : List Nat} {pair : QuadForm × LinVec}
    (h : pair ∈ stepHybReads S written m srcs) :
    ∃ a v, a ∉ written ∧ memGet m a = some v ∧ pair = (qOfPoly v, lOfPoly v) := by
  induction srcs with
  | nil => simp [stepHybReads, myFilterMap] at h
  | cons a tail ih =>
    simp only [stepHybReads, myFilterMap] at h
    cases hv : memGet m a with
    | none =>
      apply ih
      simpa only [stepHybReads, hv] using h
    | some v =>
      by_cases hc : a > S ∧ a ∉ written ∧ isQNonZero v
      · simp only [hv, decide_eq_true hc, ite_true, List.mem_cons] at h
        rcases h with he | ht
        · exact ⟨a, v, hc.2.1, hv, he⟩
        · exact ih ht
      · apply ih
        simpa only [stepHybReads, hv, decide_eq_false hc, Bool.false_eq_true, ite_false] using h

/-- Hybrid reads only collect versions that were already present at the cut. -/
theorem hybrid_address_at_cut (S : Nat) (ops : List Inst)
    {cut current final : Mem} {cost finalCost : Nat} {written : List Nat}
    (hr : runOps current cost ops = some (final, finalCost))
    (hkeep : ∀ a, a ∉ written → memGet current a = memGet cut a)
    {pair : QuadForm × LinVec} (h : pair ∈ collectSeg2Hyb S current written ops) :
    ∃ a v, memGet cut a = some v ∧ pair = (qOfPoly v, lOfPoly v) := by
  induction ops generalizing current cost written with
  | nil => simp [collectSeg2Hyb] at h
  | cons i tail ih =>
    simp only [collectSeg2Hyb] at h
    rcases List.mem_append.mp h with hstep | htail
    · obtain ⟨a, v, ha, hv, he⟩ := step_hybrid_address hstep
      exact ⟨a, v, (hkeep a ha).symm.trans hv, he⟩
    · simp only [runOps] at hr
      cases hs : stepInst current cost i with
      | none => simp [hs] at hr
      | some state =>
        obtain ⟨next, nextCost⟩ := state
        rw [hs] at hr
        obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
        simp only [hs0] at htail
        apply ih hr _ htail
        intro a ha
        rw [stepInst_other_eq hs (fun he => ha (he ▸ List.Mem.head _))]
        exact hkeep a (fun hm => ha (List.Mem.tail _ hm))

theorem hybrid_image_in_prefix (S : Nat) (ops : List Inst)
    {cut final : Mem} {cost finalCost : Nat} {prefixForms : List LinVec}
    (hr : runOps cut cost ops = some (final, finalCost))
    (hprefix : ∀ a v, memGet cut a = some v → ImInSpan prefixForms (qOfPoly v))
    {pair : QuadForm × LinVec} (h : pair ∈ collectSeg2Hyb S cut [] ops) :
    ImInSpan prefixForms pair.1 := by
  obtain ⟨a, v, hv, rfl⟩ := hybrid_address_at_cut S ops hr (fun _ _ => rfl) h
  exact hprefix a v hv

private theorem coord_zero_of_span {gs : List LinVec} {v : LinVec} {u : Fin 32}
    (hz : ∀ g ∈ gs, g u = false) (hv : InSpan linXorMod gs v) : v u = false := by
  obtain ⟨mask, hm, rfl⟩ := hv
  clear hm
  induction gs generalizing mask with
  | nil => rfl
  | cons g gs ih =>
    have htail := ih (fun w hw => hz w (List.Mem.tail _ hw)) (mask / 2)
    simp only [comb]
    split
    · change bxor (g u) (comb linXorMod gs (mask / 2) u) = false
      rw [hz g (List.Mem.head _), htail]
      rfl
    · exact htail

/-- Contracting an anchored correction at a missing input coordinate
removes the correction exactly. -/
theorem contraction_at_missing {known operands : List LinVec}
    {q correction : QuadForm} (missing : Fin 32)
    (hmissing : ∀ g ∈ known, g missing = false)
    (hsym : ∀ i j, correction i j = correction j i)
    (hanchor : ImInSpan known correction)
    (hcorrected : ImInSpan operands (qAdd q correction)) :
    InSpan linXorMod operands (iota q missing) := by
  have he : iota (qAdd q correction) missing = iota q missing := by
    funext j
    have hz := coord_zero_of_span hmissing (hanchor j)
    change correction j missing = false at hz
    change bxor (q missing j) (correction missing j) = q missing j
    rw [hsym missing j, hz, bxor_false]
  exact he ▸ hcorrected missing

/-- Contracting anywhere and projecting to missing coordinates removes
the anchored correction on those coordinates. -/
theorem contraction_on_missing {known operands : List LinVec}
    {q correction : QuadForm}
    (hanchor : ImInSpan known correction)
    (hcorrected : ImInSpan operands (qAdd q correction)) (atInput : Fin 32) :
    ∃ v, InSpan linXorMod operands v ∧
      ∀ u, (∀ g ∈ known, g u = false) → v u = iota q atInput u := by
  refine ⟨iota (qAdd q correction) atInput, hcorrected atInput, ?_⟩
  intro u hu
  have hz := coord_zero_of_span hu (hanchor atInput)
  change correction atInput u = false at hz
  change bxor (q atInput u) (correction atInput u) = q atInput u
  rw [hz, bxor_false]

end Matmul4x4.Proofs.AnchoredCutForms
