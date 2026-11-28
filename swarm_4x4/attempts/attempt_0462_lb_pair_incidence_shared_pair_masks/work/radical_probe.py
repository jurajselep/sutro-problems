"""Refine the same symmetric block bound using coordinate images of its radical."""
import json

from block_probe import ROOT, adjacency, blocks, gf_mul, rank, target


def kernel(rows):
    pivots = {}
    nullspace = []
    for i, vector in enumerate(rows):
        witness = 1 << i
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = vector, witness
                break
            rhs, combination = pivots[pivot]
            vector ^= rhs
            witness ^= combination
        if not vector:
            nullspace.append(witness)
    return nullspace


def evaluate(name, forms):
    size = len(forms[0])
    values = []
    for scale in range(1, 16):
        left = (1, 2, 4)
        right = [gf_mul(scale, x) for x in left]
        rows = blocks(forms, left, right)
        radical = kernel(rows)
        mask = (1 << size) - 1
        projection_ranks = [rank((v >> (i * size)) & mask for v in radical) for i in range(3)]
        degree_ranks = [rank(
            (rows[i] >> (j * size)) & mask
            for i in range(3 * size)) for j in range(3)]
        max_delta = max(0, max(projection_ranks) - 32)
        gap = 3 * size - len(radical) - (32 + 6 * (size - 32) - 2 * max_delta)
        values.append(dict(scale=scale, rank=3 * size - len(radical),
                           projection_ranks=projection_ranks, degree_ranks=degree_ranks,
                           radical_loss_floor=max_delta, gap=gap))
    best = max(values, key=lambda v: v["gap"])
    print(name, best, flush=True)
    return dict(name=name, directions=size, results=values)


def main():
    archive = next(ROOT.parent.glob("attempt_0405_*/work/witt_results.json"))
    cases = json.loads(archive.read_text())
    results = [evaluate("classical", target())]
    for case in cases:
        if case["name"] != "classical" and len(case["results"]) == 15:
            results.append(evaluate(case["name"], adjacency(case["edges"], case["directions"])))
    (ROOT / "work/radical_results.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
