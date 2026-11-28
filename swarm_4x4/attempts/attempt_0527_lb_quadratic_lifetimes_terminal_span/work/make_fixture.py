"""Generate a Lean replay of the seven matching rows from the positive IR."""
from pathlib import Path

from unopened_completion import build


def main():
    path = Path("work/reordered_positive.ir")
    score, _, args, kinds, _, quads, outputs, linear = build(path, with_linear=True)
    assert score == 1018
    cut = 36
    chosen = [5, 6, 7, 8, 9, 10, 11]
    read = {v for g, sources in args.items() if g <= cut for v, _ in sources if v < 0}
    assert sorted(i for i in range(32) if -i - 1 not in read) == chosen

    parity = set()
    for i in [0, 5, 10, 15]:
        parity.symmetric_difference_update([outputs[i]])
    products = []
    for gate, sources in reversed(list(args.items())):
        if gate not in parity:
            continue
        if kinds[gate] == "mul":
            if quads[gate]:
                products.append((gate, *(linear[v] for v, _ in sources)))
        else:
            for v, _ in sources:
                parity.symmetric_difference_update([v])
    products.reverse()
    pre = [(x, y) for g, x, y in products if g <= cut]
    post = [(x, y) for g, x, y in products if g > cut]
    touched = [g for g, x, y in products if g > cut and any((x | y) >> i & 1 for i in chosen)]
    assert len(touched) == 7
    print("Identity character touching gates:", touched)
    pair_list = lambda xs: "[" + ", ".join(f"(form {x}, form {y})" for x, y in xs) + "]"
    f = Path("work/Fixture.lean")
    f.write_text(f'''import Matmul4x4.Proofs.UnopenedMatching

open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.UnopenedMatching

namespace UnopenedFixture

private def form (mask : Nat) : LinVec := fun i => mask.testBit i.val
private def pre : List (LinVec × LinVec) := {pair_list(pre)}
private def post : List (LinVec × LinVec) := {pair_list(post)}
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
''')


if __name__ == "__main__":
    main()
