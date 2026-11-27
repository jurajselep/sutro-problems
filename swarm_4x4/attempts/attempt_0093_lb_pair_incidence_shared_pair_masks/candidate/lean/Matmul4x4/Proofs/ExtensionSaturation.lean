import Matmul4x4.Proofs.CharacterRows

namespace Matmul4x4.Proofs.ExtensionSaturation

open CharacterRows Pigeonhole

private def tagXor (a b : Fin 16) : Fin 16 := Fin.ofNat 16 (a.val ^^^ b.val)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 14000000 in
private theorem charBit_tagXor (f a b : Fin 16) :
    charBit f (tagXor a b) = bxor (charBit f a) (charBit f b) := by
  have h : (finList 16).all (fun f => (finList 16).all (fun a => (finList 16).all
    (fun b => charBit f (tagXor a b) == bxor (charBit f a) (charBit f b)))) = true := by
    decide
  exact eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _ h f) a) b)

private def commonZero (a b c f : Fin 16) : Bool :=
  (f != 0) && !(charBit f a) && !(charBit f b) && !(charBit f c)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 14000000 in
private theorem three_equations (a b c : Fin 16) :
    ∃ f : Fin 16, commonZero a b c f = true := by
  have h : (finList 16).all (fun a => (finList 16).all (fun b => (finList 16).all
    (fun c => (finList 16).any (commonZero a b c)))) = true := by decide
  obtain ⟨f, _, hf⟩ := List.any_eq_true.mp
    (forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _ h a) b) c)
  exact ⟨f, hf⟩

/-- Three adjacent pair differences admit a common nonzero binary character. -/
theorem equal_pairs (a b c d e g : Fin 16) :
    ∃ f : Fin 16, f ≠ 0 ∧ charBit f a = charBit f b ∧
      charBit f c = charBit f d ∧ charBit f e = charBit f g := by
  obtain ⟨f, hf⟩ := three_equations (tagXor a b) (tagXor c d) (tagXor e g)
  have equal (x y : Bool) (h : bxor x y = false) : x = y := by
    cases x <;> cases y <;> first | rfl | contradiction
  simp only [commonZero, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
    charBit_tagXor] at hf
  exact ⟨f, hf.1.1.1, equal _ _ hf.1.1.2, equal _ _ hf.1.2, equal _ _ hf.2⟩

private def paired4 (a b : Bool) : Nat := (if a then 3 else 0) + (if b then 12 else 0)
private def paired6 (a b c : Bool) : Nat := paired4 a b + (if c then 48 else 0)

/-- Every nonempty adjacent-pair mask on a four-edge path or cycle is singular. -/
theorem inactive_four_edges (a b c d : Fin 16)
    (h : ∀ f : Fin 16, f ≠ 0 → charBit f a = charBit f b → charBit f c = charBit f d →
      paired4 (charBit f a) (charBit f c) ≠ 3 ∧
      paired4 (charBit f a) (charBit f c) ≠ 12 ∧ paired4 (charBit f a) (charBit f c) ≠ 15) :
    ∃ f : Fin 16, f ≠ 0 ∧ charBit f a = false ∧ charBit f b = false ∧
      charBit f c = false ∧ charBit f d = false := by
  obtain ⟨f, hf, hab, hcd, _⟩ := equal_pairs a b c d 0 0
  have hgood := h f hf hab hcd
  have hz : charBit f a = false ∧ charBit f c = false := by
    cases ha : charBit f a <;> cases hc : charBit f c <;> simp_all [paired4]
  exact ⟨f, hf, hz.1, hab.symm.trans hz.1, hz.2, hcd.symm.trans hz.2⟩

/-- The seven forbidden paired masks on a six-cycle force total inactivity. -/
theorem inactive_six_cycle (a b c d e g : Fin 16)
    (h : ∀ f : Fin 16, f ≠ 0 → charBit f a = charBit f b → charBit f c = charBit f d →
      charBit f e = charBit f g →
      !(#[3, 12, 15, 48, 51, 60, 63].contains
        (paired6 (charBit f a) (charBit f c) (charBit f e))) = true) :
    ∃ f : Fin 16, f ≠ 0 ∧ charBit f a = false ∧ charBit f b = false ∧
      charBit f c = false ∧ charBit f d = false ∧ charBit f e = false ∧ charBit f g = false := by
  obtain ⟨f, hf, hab, hcd, heg⟩ := equal_pairs a b c d e g
  have hgood := h f hf hab hcd heg
  have hz : charBit f a = false ∧ charBit f c = false ∧ charBit f e = false := by
    cases ha : charBit f a <;> cases hc : charBit f c <;> cases he : charBit f e <;>
      simp_all [paired6, paired4] <;> revert hgood <;> decide
  exact ⟨f, hf, hz.1, hab.symm.trans hz.1, hz.2.1, hcd.symm.trans hz.2.1,
    hz.2.2, heg.symm.trans hz.2.2⟩

/-- At the putative equality, every inactive projection loss vanishes. -/
theorem tight_loss (P D defect bad totalLoss : Nat)
    (hcap : P + D ≤ 84)
    (hdefect : 3 * defect + D ≤ 2 * P + 2 * bad)
    (hproject : 840 + 2 * totalLoss ≤ 15 * (D + defect))
    (hbad : 6 * bad ≤ totalLoss) :
    P + D = 84 ∧ 3 * defect + D = 2 * P ∧ bad = 0 ∧ totalLoss = 0 := by omega

/-- A tight component with an inactive defect rules out the putative equality.
    If there is no such component, a disjoint union of edges has D = 2P. -/
theorem strict_cut (P D defect bad totalLoss : Nat)
    (hsat : D + 2 * P = 120)
    (hdefect : 3 * defect + D ≤ 2 * P + 2 * bad)
    (hproject : 840 + 2 * totalLoss ≤ 15 * (D + defect))
    (hbad : 6 * bad ≤ totalLoss)
    (hcomponent : 3 * defect + D = 2 * P → bad = 0 → totalLoss = 0 → D = 2 * P) :
    85 ≤ P + D := by
  by_cases hn : 85 ≤ P + D
  · exact hn
  obtain ⟨ht, hd, hb, hl⟩ := tight_loss P D defect bad totalLoss (by omega) hdefect hproject hbad
  have he := hcomponent hd hb hl
  omega

end Matmul4x4.Proofs.ExtensionSaturation
