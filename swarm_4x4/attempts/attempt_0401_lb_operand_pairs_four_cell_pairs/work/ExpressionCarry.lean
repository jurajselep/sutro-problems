import Matmul4x4.Proofs.SignLift

open Matmul4x4.SignLift

private def expr : Expr := (.add (.add (.add (.add (.add (.add (.const (-3)) (.mul (.var 82) (.mul (.var 6) (.mul (.var 77) (.var 76))))) (.add (.mul (.var 82) (.mul (.var 6) (.var 77))) (.mul (.var 90) (.mul (.var 74) (.var 88))))) (.mul (.var 82) (.mul (.add (.const (1)) (.var 72)) (.mul (.var 77) (.var 76))))) (.add (.var 6) (.mul (.var 91) (.add (.mul (.var 82) (.mul (.var 6) (.var 77))) (.mul (.var 90) (.mul (.var 74) (.var 88))))))) (.add (.mul (.var 82) (.mul (.var 6) (.mul (.var 77) (.var 76)))) (.mul (.var 96) (.mul (.var 56) (.mul (.var 6) (.mul (.var 51) (.mul (.var 50) (.mul (.var 20) (.var 16))))))))) (.add (.mul (.var 82) (.mul (.add (.const (1)) (.var 72)) (.mul (.var 77) (.var 76)))) (.mul (.var 96) (.mul (.var 56) (.mul (.var 51) (.mul (.var 50) (.mul (.var 20) (.var 16))))))))
private def sites : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 34, 36, 37, 39, 40, 42, 43, 45, 46, 47, 48, 49, 50, 51, 54, 56, 58, 59, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 80, 82, 84, 85, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 106, 108, 110, 111, 113, 114, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 136, 138, 140, 141, 143, 144, 146, 147, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 166, 168, 170, 171, 173, 174, 176, 177, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 196, 198, 200, 201, 203, 204, 206, 207, 209, 210, 211, 212, 213]
private def negative : List Nat := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 32, 40, 47, 48, 49, 50, 51, 54, 62, 68, 69, 70, 71, 73, 74, 75, 76, 77, 80, 88, 99, 100, 101, 102, 103, 106, 114, 129, 130, 131, 132, 133, 136, 144, 154, 155, 156, 157, 159, 160, 161, 162, 163, 166, 174, 189, 190, 191, 192, 193, 196, 204]

private def base (i : Nat) : Int := if negative.contains i then -1 else 1
private def changed (j i : Nat) : Int := if j == i then -base i else 0
private def difference (j : Nat) : Int :=
  expr.eval (fun i => base i + 2 * changed j i) - expr.eval base

private theorem baseResidue : expr.eval base % 4 = 2 := by decide
private theorem differences : sites.all (fun j => difference j % 4 == 0) = true := by decide

private theorem sumDifferences (selected : List Nat)
    (h : ∀ i ∈ selected, i ∈ sites) :
    ((selected.map difference).sum : Int) % 4 = 0 := by
  induction selected with
  | nil => decide
  | cons i rest ih =>
    have hi : (difference i % 4 == 0) = true :=
      (List.all_eq_true.mp differences) i (h i (by simp))
    have hr := ih (fun j hj => h j (by simp [hj]))
    simp only [beq_iff_eq] at hi
    simp only [List.map_cons, List.sum_cons]
    omega

theorem WinogradRewire.no_lift (selected : List Nat)
    (h : ∀ i ∈ selected, i ∈ sites) :
    expr.eval (fun i => base i + 2 * sumChanges (selected.map changed) i) % 4 = 2 := by
  obtain ⟨r, hr⟩ := expr.independent_changes base (selected.map changed)
  simp only [List.map_map] at hr
  change _ - expr.eval base = (selected.map difference).sum + 4*r at hr
  have hs := sumDifferences selected h
  have hb := baseResidue
  omega

#print axioms WinogradRewire.no_lift
