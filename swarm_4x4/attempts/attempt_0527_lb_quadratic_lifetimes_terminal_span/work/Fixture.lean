import Matmul4x4.Proofs.UnopenedMatching

open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.UnopenedMatching

namespace UnopenedFixture

private def form (mask : Nat) : LinVec := fun i => mask.testBit i.val
private def pre : List (LinVec × LinVec) := [(form 4096, form 524288), (form 8192, form 8388608), (form 16384, form 134217728), (form 1, form 65536), (form 2, form 1048576), (form 4, form 16777216), (form 8, form 268435456)]
private def post : List (LinVec × LinVec) := [(form 32768, form 2147483648), (form 16, form 131072), (form 32, form 2097152), (form 64, form 33554432), (form 128, form 536870912), (form 256, form 262144), (form 512, form 4194304), (form 1024, form 67108864), (form 2048, form 1073741824)]
private def a (i : Fin 7) : Fin 32 := ⟨i.val + 5, by omega⟩
private def b (i : Fin 7) : Fin 32 :=
  ⟨16 + 4 * ((i.val + 5) % 4) + (i.val + 5) / 4, by omega⟩

private theorem distinctB : ∀ i j, b i = b j → i = j := by decide
private theorem disjoint : ∀ i j, a i ≠ b j := by decide

theorem fixture_quota : 7 ≤ (post.filter (touches a)).length := by
  apply unopened_matching_quota pre post a b distinctB disjoint
  · have h : (pre.all fun p => !(touches a p)) = true := by decide
    intro p hp
    have hh := List.all_eq_true.mp h p hp
    simpa using hh
  · have h : ∀ (i : Fin 7) (j : Fin 32),
        sumWedges (pre ++ post) (a i) j = unitVec (b i) j := by decide
    intro i
    funext j
    exact h i j

theorem fixture_attained : (post.filter (touches a)).length = 7 := by decide

#print axioms fixture_quota
#print axioms fixture_attained

end UnopenedFixture
