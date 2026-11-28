"""Generate a sparse identity-minor certificate for the 3722 boundary."""
from koszul_probe import tensor

u = tuple(range(7))
cols = [(v, x) for v in range(32) for x in range(7)]
rows = [(o, i, j) for o in range(16) for i in range(7) for j in range(i+1, 7)]
row_index = {r: k for k, r in enumerate(rows)}
terms = tensor(u)
basis = {}
for c, (v, x) in enumerate(cols):
    vec = 0
    for i, partner, o in terms:
        if v == partner and i != x:
            vec ^= 1 << row_index[o, min(i, x), max(i, x)]
    witness = 1 << c
    while vec:
        p = vec.bit_length() - 1
        if p not in basis:
            basis[p] = vec, witness
            break
        v0, w0 = basis[p]
        vec ^= v0
        witness ^= w0

pivots = sorted(basis)
for i, p in enumerate(pivots):
    v0, w0 = basis[p]
    for q in pivots[:i]:
        if v0 >> q & 1:
            v1, w1 = basis[q]
            v0 ^= v1
            w0 ^= w1
    assert all(bool(v0 >> q & 1) == (p == q) for q in pivots)
    basis[p] = v0, w0
assert len(pivots) == 108


def lean_tuple(xs):
    return "(" + ", ".join(map(str, xs)) + ")"


line_cols = [
    "  [" + ", ".join(lean_tuple(c) for j, c in enumerate(cols)
                     if basis[p][1] >> j & 1) + "]"
    for p in pivots]
line_rows = ["  " + lean_tuple(rows[p]) for p in pivots]
print('''import Matmul4x4.Proofs.UnopenedKoszul

open Matmul4x4.Proofs Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.UnopenedKoszul

namespace KoszulFixture
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def u (i : Fin 7) : Fin 32 := ⟨i.val, by omega⟩

private def target (c : Col 7) : Vec 7 := fun (o,i,j) =>
  ((cOutIdx o (u i) c.1 && (j == c.2)) ^^ (cOutIdx o (u j) c.1 && (i == c.2)))

private def witnesses : List (List (Col 7)) := [''')
print(",\n".join(line_cols))
print("]\n\nprivate def observations : Array (Row 7) := #[")
print(",\n".join(line_rows))
print(''']
private def observe (j : Nat) : Row 7 := observations.getD j (0,0,0)

private theorem identity_minor : ∀ (i j : Fin 108),
    nthDef (rowXor 7).zero (witnesses.map (combine target)) i.val (observe j.val) =
      (i.val == j.val) := by decide

theorem eighteen_incidences (ps : List Product)
    (correct : ∀ c, target c = totalColumns ps u c) :
    18 ≤ totalIncidence ps u := by
  have h := incidence_quota ps u target witnesses observe correct
    (fun i j hi hj => identity_minor ⟨i, hi⟩ ⟨j, hj⟩)
  change 108 ≤ 6 * totalIncidence ps u at h
  omega

#print axioms eighteen_incidences
end KoszulFixture''')
