"""Search for a relabeling surviving every retimed exterior quotient cut."""
import random
from exterior_probe import ANCHORS, COORDS, insert, json, stage_events, tier, wedge


def reduce(basis, vector):
    for i, row in basis:
        if vector >> i & 1:
            vector ^= row
    return vector


def quotient_tests(data):
    events = stage_events(data, "retimed")
    by_signature = {}
    for options, (_, a, b) in zip(events, data["products"], strict=True):
        signature = tuple(sorted((tier(a), tier(b))))
        count, _ = by_signature.get(signature, (0, None))
        by_signature[signature] = count + 1, options
    classes = sorted(by_signature.items())
    for mask in range(1 << len(classes)):
        basis = {}
        outside = 0
        for i, (_, (count, options)) in enumerate(classes):
            if mask >> i & 1:
                for a, b in options:
                    insert(basis, wedge(a, b))
            else:
                outside += count
        if outside >= 16:
            continue
        rows = sorted(basis.items(), reverse=True)
        residues = [[0] * 32 for _ in range(32)]
        for (a, b), k in COORDS.items():
            if b < 32:
                residues[a][b] = residues[b][a] = reduce(rows, 1 << k)
        omitted = [sig for i, (sig, _) in enumerate(classes) if not (mask >> i & 1)]
        yield outside, omitted, residues


def score(labels, tests):
    ranks = []
    for outside, _, r in tests:
        pivots = {}
        for i in range(0, 16, 4):
            a, b, c, d = (r[u] for u in labels[i:i+4])
            for j in range(16, 20):
                insert(pivots, a[labels[j]] ^ b[labels[j+4]] ^
                       c[labels[j+8]] ^ d[labels[j+12]])
        ranks.append(len(pivots))
    score = sum(max(0, rank - cut[0]) for rank, cut in zip(ranks, tests))
    return score, ranks


def main():
    rng = random.Random(273)
    output = {}
    for path in sorted(ANCHORS.glob("anchor-*.json")):
        tests = list(quotient_tests(json.loads(path.read_text())))
        best = None
        best_labels = None
        for restart in range(40):
            labels = rng.sample(range(32), 32)
            cost, ranks = score(labels, tests)
            for step in range(1000):
                a, b = rng.sample(range(32), 2)
                labels[a], labels[b] = labels[b], labels[a]
                new, candidate_ranks = score(labels, tests)
                if new <= cost or rng.random() < 0.03:
                    cost, ranks = new, candidate_ranks
                else:
                    labels[a], labels[b] = labels[b], labels[a]
                if best is None or cost < best[0]:
                    best = cost, ranks
                    best_labels = labels[:]
                if best[0] == 0:
                    break
            if best[0] == 0:
                break
        assert score(best_labels, tests) == best
        output[path.stem] = dict(labels=best_labels, score=best[0],
                                 cuts=[dict(outside=cut[0], omitted=cut[1], rank=rank)
                                       for rank, cut in zip(best[1], tests)])
        print(path.stem, output[path.stem], flush=True)
    from pathlib import Path
    Path("work/quotient_relabels.json").write_text(json.dumps(output, indent=2) + "\n")


if __name__ == "__main__":
    main()
