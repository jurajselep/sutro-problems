"""Exact bit-vector elimination of inverse pairings on image intersections."""
from itertools import combinations
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
INVERSE = (0, 1, 9, 14, 13, 11, 7, 6, 15, 2, 12, 5, 10, 4, 3, 8)


def dot(x, y):
    return (x & y).bit_count() % 2


def reduce_word(vector, witness, basis):
    while vector:
        pivot = vector.bit_length() - 1
        if pivot not in basis:
            break
        column, coefficient = basis[pivot]
        vector ^= column
        witness ^= coefficient
    return vector, witness


def echelon(columns):
    basis = {}
    for i, column in enumerate(columns):
        vector, witness = reduce_word(column, 1 << i, basis)
        if vector:
            basis[vector.bit_length() - 1] = vector, witness
    return basis


def intersect(independent, basis):
    residual_basis = {}
    common = []
    for vector in independent:
        residual = vector
        for pivot in sorted(basis, reverse=True):
            if residual >> pivot & 1:
                residual ^= basis[pivot][0]
        residual, witness = reduce_word(residual, vector, residual_basis)
        if residual:
            residual_basis[residual.bit_length() - 1] = residual, witness
        else:
            common.append(witness)
    return common


def graph_matrices(edges, size):
    out = {}
    for f in range(1, 16):
        columns = [0] * size
        for i, j, t in edges:
            if dot(f, t):
                columns[i] ^= 1 << j
                columns[j] ^= 1 << i
        out[f] = columns
    return out


def check(name, matrices):
    basis = {f: echelon(a) for f, a in matrices.items()}
    eligible = [f for f, b in basis.items() if len(b) == 32]
    triple_results = []
    pair_count = 0
    for length in (2, 3):
        for chars in combinations(eligible, length):
            f, g = chars[:2]
            if length == 3 and INVERSE[f] ^ INVERSE[g] ^ INVERSE[chars[2]]:
                continue
            common = [column for column, _ in basis[f].values()]
            for c in chars[1:]:
                common = intersect(common, basis[c])
            k = len(common)
            assert len(echelon(common)) == k
            packed_rows = [0] * k
            for c in chars:
                for i, x in enumerate(common):
                    residual, preimage = reduce_word(x, 0, basis[c])
                    assert residual == 0
                    packed_rows[i] ^= sum(dot(preimage, y) << j for j, y in enumerate(common))
            rank = len(echelon(packed_rows))
            assert rank % 2 == 0
            if length == 2:
                assert len(basis[f ^ g]) == 64 - 2 * k + rank
                pair_count += 1
            else:
                result = dict(chars=chars, dimension=k, rank=rank)
                if rank:
                    i = next(i for i, row in enumerate(packed_rows) if row)
                    j = packed_rows[i].bit_length() - 1
                    x, y = common[i], common[j]
                    result.update(witness=[x, y], pairings=[
                        dot(reduce_word(x, 0, basis[c])[1], y) for c in chars
                    ])
                triple_results.append(result)
    summary = dict(name=name, pairs=pair_count, triples=len(triple_results),
                   violated=sum(t["rank"] > 0 for t in triple_results),
                   max_rank=max((t["rank"] for t in triple_results), default=0))
    print(summary, flush=True)
    return dict(summary=summary, triples=triple_results)


def classical():
    source = ROOT / "candidate/lean/Matmul4x4/Proofs/LeafCharacterInverses.lean"
    words = source.read_text().split("private def formRows", 1)[1].split("private def inverseCols", 1)[0]
    rows = [list(map(int, row.split(", "))) for row in re.findall(r"#\[([0-9, ]+)\]", words)]
    assert len(rows) == 16 and all(len(row) == 32 for row in rows)
    edges = [(i, j, sum(((rows[1 << k][i] >> j) & 1) << k for k in range(4)))
             for i, j in combinations(range(32), 2)]
    matrices = graph_matrices([(i, j, t) for i, j, t in edges if t], 32)
    assert all(matrices[f] == rows[f] for f in matrices)
    return matrices


def cycle_spread():
    """Two four-cycles per tag plane in the multiplicative GF(4) spread."""
    # Multiplication by x in the companion basis for x^4 + x + 1.
    def times_x(t):
        return ((t << 1) & 15) ^ (3 if t & 8 else 0)

    planes = []
    covered = set()
    for a in range(1, 16):
        if a in covered:
            continue
        b = times_x(times_x(a)) ^ times_x(a)  # (x^2+x) has order 3.
        plane = {a, b, a ^ b}
        assert len(plane) == 3 and not covered & plane
        covered.update(plane)
        planes.append((a, b))
    assert len(planes) == 5 and len(covered) == 15
    edges = []
    for i, (a, b) in enumerate(planes * 2):
        tags = (a, b, a, a ^ b)
        edges.extend((4 * i + j, 4 * i + (j + 1) % 4, t) for j, t in enumerate(tags))
    matrices = graph_matrices(edges, 40)
    assert all(len(echelon(a)) == sum(x != 0 for x in a) == 32 for a in matrices.values())
    return matrices


def main():
    path = next(ROOT.parent.glob("attempt_0262*/work/counterexamples.json"))
    archive = json.loads(path.read_text())
    cases = [*archive["rank_only_counterexamples"], archive["fresh_rank_only_counterexample"]]
    results = [check(case["archive"], graph_matrices(case["edges"], case["directions"]))
               for case in cases]
    results.append(check("leaf-free 40-product cycle spread", cycle_spread()))
    results.append(check("classical 64-product graph", classical()))
    assert results[-1]["summary"]["violated"] == 0
    (ROOT / "work/probe.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
