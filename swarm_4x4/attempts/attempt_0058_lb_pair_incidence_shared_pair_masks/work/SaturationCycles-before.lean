import Matmul4x4.Proofs.Pigeonhole

namespace Matmul4x4.Proofs.SaturationCycles

open Pigeonhole

/-- The six-edge masks whose selected graph has only nonsingular
    nonempty components. The list consists of the cyclic masks with odd
    positive runs, including the empty mask. -/
def admissibleSix : List (Fin 64) :=
  [0, 1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 17, 18, 20, 21, 23, 28, 29,
   31, 32, 34, 35, 36, 40, 42, 43, 46, 47, 49, 53, 55, 56, 58, 59, 61, 62]

private def good (m : Fin 64) : Bool := (7900102223763818423 : Nat).testBit m.val

private theorem good_of_mem (m : Fin 64) (h : m ∈ admissibleSix) : good m = true := by
  have hall : (finList 64).all (fun m => decide (m ∈ admissibleSix → good m = true)) = true := by decide
  exact (of_decide_eq_true (forall_fin_of_all _ hall m)) h

private def extend (vs : List (Fin 64)) (t : Fin 64) : List (Fin 64) :=
  vs ++ vs.map (fun a => a ^^^ t)

private def extendAll (vs : List (Fin 64)) : List (List (Fin 64)) :=
  (admissibleSix.filter fun t =>
    !(vs.contains t) && vs.all (fun a => good (a ^^^ t))).map (extend vs)

private def spans : Nat → List (List (Fin 64))
  | 0 => [[0]]
  | n + 1 => (spans n).flatMap extendAll

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem no_four_dimensional_span : spans 4 = [] := by decide

private theorem extend_mem {n : Nat} {vs : List (Fin 64)} {t : Fin 64}
    (hv : vs ∈ spans n) (ht : t ∈ admissibleSix) (hne : t ∉ vs)
    (ha : ∀ a ∈ vs, a ^^^ t ∈ admissibleSix) : extend vs t ∈ spans (n+1) := by
  apply List.mem_flatMap.mpr
  refine ⟨vs, hv, List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, ?_⟩, rfl⟩⟩
  simp [hne, List.all_eq_true, fun a h => good_of_mem _ (ha a h)]

private def prefix (n : Nat) : List (Fin 16) :=
  (finList (2 ^ n)).map (fun f => Fin.ofNat 16 f.val)

private theorem prefix_step {n : Nat} (hn : n < 4) :
    prefix (n+1) = prefix n ++ (prefix n).map (fun f => f ^^^ Fin.ofNat 16 (2 ^ n)) := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem pivot_not_mem {n : Nat} (hn : n < 4) :
    Fin.ofNat 16 (2 ^ n) ∉ prefix n := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- Six-cycle character masks in an admissible pencil have a nontrivial
    common annihilator, even without testing the specialized determinant. -/
theorem six_inactive (mask : Fin 16 → Fin 64)
    (hadd : ∀ a b, mask (a ^^^ b) = mask a ^^^ mask b)
    (hgood : ∀ f, mask f ∈ admissibleSix) :
    ∃ f : Fin 16, f ≠ 0 ∧ mask f = 0 := by
  have hz : mask 0 = 0 := by simpa using hadd 0 0
  by_contra! h
  have hinj (a b : Fin 16) (he : mask a = mask b) : a = b := by
    have hab : mask (a ^^^ b) = 0 := by simp [hadd, he]
    have hab' : a ^^^ b = 0 := by
      by_contra hn
      exact h _ hn hab
    have hfin : (a.val ^^^ b.val) < 16 := Nat.xor_lt_two_pow a.isLt b.isLt
    have hnat : a.val ^^^ b.val = 0 := by
      simpa [Fin.xor_val, Nat.mod_eq_of_lt hfin] using congrArg Fin.val hab'
    apply Fin.ext
    have := congrArg (fun x : Nat => x ^^^ b.val) hnat
    simpa [Nat.xor_assoc] using this
  have hs : ∀ n, n ≤ 4 → (prefix n).map mask ∈ spans n := by
    intro n hn
    induction n with
    | zero => simpa [prefix, spans, finList, hz]
    | succ n ih =>
      have hl : n < 4 := by omega
      have hold := ih (by omega)
      let t : Fin 16 := Fin.ofNat 16 (2 ^ n)
      have hnew : extend ((prefix n).map mask) (mask t) ∈ spans (n+1) := by
        apply extend_mem hold (hgood t)
        · intro ht
          obtain ⟨a, ha, he⟩ := List.mem_map.mp ht
          exact pivot_not_mem hl (hinj _ _ he ▸ ha)
        · intro a ha
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
          rw [← hadd]
          exact hgood _
      rw [prefix_step hl, List.map_append, List.map_map]
      simpa [extend, List.map_map, Function.comp_def, t, hadd] using hnew
  simpa [no_four_dimensional_span] using hs 4 (by decide)

end Matmul4x4.Proofs.SaturationCycles
