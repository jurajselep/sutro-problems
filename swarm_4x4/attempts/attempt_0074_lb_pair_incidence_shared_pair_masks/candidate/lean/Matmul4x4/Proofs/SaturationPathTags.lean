import Matmul4x4.Proofs.CharacterRows

namespace Matmul4x4.Proofs.SaturationPathTags

open CharacterRows Pigeonhole

/-- State of the trailing run of selected edges. -/
inductive Run
  | empty | odd | positiveEven

/-- A selected path mask is admissible when every nonempty run has odd length. -/
def admissible : Run → List Bool → Bool
  | .positiveEven, [] => false
  | _, [] => true
  | .positiveEven, false :: _ => false
  | _, false :: tail => admissible .empty tail
  | .odd, true :: tail => admissible .positiveEven tail
  | _, true :: tail => admissible .odd tail

private def pairImplies (a b c : Fin 16) : Bool :=
  (finList 16).all fun f => !(charBit f a && charBit f b) || charBit f c

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem forced_tag (a b c : Fin 16) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ f, charBit f a = true → charBit f b = true → charBit f c = true) :
    c = a ∨ c = b := by
  have ht : (finList 16).all (fun i => (finList 16).all (fun j =>
      (finList 16).all (fun k => decide
        (i ≠ 0 → j ≠ 0 → pairImplies i j k = true → k = i ∨ k = j)))) = true := by decide
  apply of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _ ht a) b) c) ha hb
  unfold pairImplies
  apply List.all_eq_true.mpr
  intro f _
  cases hfa : charBit f a <;> cases hfb : charBit f b <;> simp [hfa, hfb, h f]

set_option maxRecDepth 4096 in
private theorem selects_pair (a b : Fin 16) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ f, charBit f a = true ∧ charBit f b = true := by
  have ht : (finList 16).all (fun i => (finList 16).all (fun j =>
      decide (i ≠ 0 → j ≠ 0 →
        (finList 16).any (fun f => charBit f i && charBit f j) = true))) = true := by decide
  obtain ⟨f, _, hf⟩ := List.any_eq_true.mp
    (of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ ht a) b) ha hb)
  exact ⟨f, Bool.and_eq_true_iff.mp hf⟩

def adjacentDistinct : List (Fin 16) → Prop
  | a :: b :: tail => a ≠ b ∧ adjacentDistinct (b :: tail)
  | _ => True

/-- Each pair after the first edge consists of any intervening tag and a
    repeat of the first tag. This inductive form also certifies even vertex count. -/
inductive AlternatingTail (a : Fin 16) : List (Fin 16) → Prop
  | nil : AlternatingTail a []
  | pair (b : Fin 16) {tail : List (Fin 16)} :
      AlternatingTail a tail → AlternatingTail a (b :: a :: tail)

private theorem classify_tail (a : Fin 16) (ha : a ≠ 0) (tail : List (Fin 16))
    (hn : ∀ b ∈ tail, b ≠ 0) (hd : adjacentDistinct tail)
    (hf : ∀ f, charBit f a = true →
      admissible .odd (tail.map (charBit f)) = true) :
    AlternatingTail a tail := by
  match tail with
  | [] => exact .nil
  | [b] =>
    obtain ⟨f, hfa, hfb⟩ := selects_pair a b ha (hn b (by simp))
    have h := hf f hfa
    simp [admissible, hfb] at h
  | b :: c :: tail =>
    have hb := hn b (by simp)
    have hbc : b ≠ c := hd.1
    have hac : c = a := by
      rcases forced_tag a b c ha hb (fun f hfa hfb => by
        have hh := hf f hfa
        cases hfc : charBit f c <;> simp [admissible, hfb, hfc] at hh ⊢) with he | he
      · exact he
      · exact False.elim (hbc he.symm)
    subst c
    apply AlternatingTail.pair
    apply classify_tail a ha tail (fun d hm => hn d (by simp [hm]))
    · cases tail with
      | nil => trivial
      | cons d rest => exact hd.2.2
    · intro f hfa
      have hh := hf f hfa
      cases hfb : charBit f b <;> simpa [admissible, hfa, hfb] using hh

/-- Every saturated path certificate has repeated tags on alternate edges. -/
theorem classify_path (a : Fin 16) (tail : List (Fin 16))
    (ha : a ≠ 0) (hn : ∀ b ∈ tail, b ≠ 0) (hd : adjacentDistinct tail)
    (hf : ∀ f, admissible .empty ((a :: tail).map (charBit f)) = true) :
    AlternatingTail a tail := by
  apply classify_tail a ha tail hn hd
  intro f hfa
  simpa [admissible, hfa] using hf f

theorem even_vertex_count {a : Fin 16} {tail : List (Fin 16)}
    (h : AlternatingTail a tail) : (tail.length + 2) % 2 = 0 := by
  induction h with
  | nil => decide
  | pair b h ih => simp only [List.length_cons]; omega

end Matmul4x4.Proofs.SaturationPathTags
