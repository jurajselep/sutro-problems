"""Replay saved tier pools and lower-bound omitted products via input restriction."""
from collections import Counter, defaultdict
from itertools import permutations
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
OLD = next(ROOT.parent.glob("attempt_0273_*/work"))
sys.path.insert(0, str(OLD))
from exterior_probe import ANCHORS, PRIOR, insert, outputs, physical_control, stage_events, support, tier, wedge

DIM = 34
CHARACTERS = sorted(
    {1 << i for i in range(16)}
    | {sum(1 << (4*i+j) for i, j in enumerate(p)) for p in permutations(range(4))}
    | {0xFFFF, 0x6996, 0x1249, 0x842F}
)


def reduce_form(form, basis):
    for pivot, row in basis:
        if form >> pivot & 1:
            form ^= row
    return form


def span(forms):
    basis = {}
    for form in forms:
        insert(basis, form)
    return sorted(basis.items(), reverse=True)


def residual_pairs(pairs, basis):
    forms = {x for pair in pairs for x in pair}
    residual = {x: reduce_form(x, basis) for x in forms}
    return triples((residual[a], residual[b]) for a, b in pairs)


def triples(pairs):
    return sorted({tuple(sorted((a, b, a ^ b))) for a, b in pairs if a and b and a != b})


def greedy(pairs, seeds, latest_first):
    basis = span(seeds)
    remaining = residual_pairs(pairs, basis)
    while remaining:
        freq = Counter(x for triple in remaining for x in triple)
        choice = max(freq, key=lambda x: (freq[x], x if latest_first else -x))
        pivot = choice.bit_length() - 1
        basis.append((pivot, choice))
        basis.sort(reverse=True)
        remaining = triples(
            (a ^ (choice if a >> pivot & 1 else 0), b ^ (choice if b >> pivot & 1 else 0))
            for a, b, _ in remaining
        )
    assert not residual_pairs(pairs, basis)
    return tuple(basis)


def matrix_rows(a, b):
    return [((b if a >> i & 1 else 0) ^ (a if b >> i & 1 else 0)) for i in range(DIM)]


def character_rows(labels, basis):
    coordinates = [reduce_form(1 << k, basis) for k in labels]
    rows = [[0] * DIM for _ in range(16)]
    for i in range(4):
        for j in range(4):
            for k in range(4):
                a, b = coordinates[4*i+k], coordinates[16+4*k+j]
                for n in range(DIM):
                    rows[4*i+j][n] ^= (b if a >> n & 1 else 0) ^ (a if b >> n & 1 else 0)
    return rows


def rank_bound(labels, basis):
    rows = character_rows(labels, basis)
    best = (0, 0)
    for character in CHARACTERS:
        matrix = [0] * DIM
        for i in support(character):
            matrix = [a ^ b for a, b in zip(matrix, rows[i])]
        rank = len(span(matrix))
        assert rank % 2 == 0
        best = max(best, (rank // 2, character))
    return best


def analyse(events, signatures, labelings):
    pools = defaultdict(set)
    counts = Counter(signatures)
    for options, signature in zip(events, signatures, strict=True):
        pools[signature].update(options)
    classes = sorted(pools)
    targets = {name: outputs(labels) for name, labels in labelings.items()}
    exterior = {}
    for signature, pairs in pools.items():
        ext = {}
        for a, b in sorted(pairs):
            insert(ext, wedge(a, b))
        exterior[signature] = tuple(ext.values())
    result = {name: [] for name in labelings}
    for mask in range(1 << len(classes)):
        included = [s for i, s in enumerate(classes) if mask >> i & 1]
        omitted = [s for s in classes if s not in included]
        budget = sum(counts[s] for s in omitted)
        pairs = set().union(*(pools[s] for s in included))
        seeds = [(), (1 << 32, 1 << 33)]
        seeds += [tuple(1 << i for i in range(n)) for n in (4, 9)]
        for signature in included:
            seeds.extend(tuple(sorted({p[i] for p in pools[signature]})) for i in (0, 1))
        killed = sorted({greedy(pairs, s, tie) for s in seeds for tie in (False, True)})
        # No pivot outside the original coordinates has to be killed for soundness:
        # the target extends by zero on the archive's extra formal coordinates.
        old_basis = {}
        for s in included:
            for vector in exterior[s]:
                insert(old_basis, vector)
        for name, labels in labelings.items():
            basis = old_basis.copy()
            quotient = sum(insert(basis, v) for v in targets[name])
            (required, character), _, restriction = max(
                (rank_bound(labels, kill), -len(kill), kill) for kill in killed
            )
            result[name].append(dict(omitted=omitted, budget=budget, quotient=quotient,
                                     required=required, character=character,
                                     killing_forms=[row for _, row in restriction],
                                     candidates=len(killed)))
    return result


def main():
    identity = list(range(32))
    control = physical_control(ROOT / "candidate/best_4x4.ir")
    signatures = []
    for line in (ROOT / "candidate/best_4x4.ir").read_text().splitlines()[1:-1]:
        op, args = line.split()
        if op == "mul":
            _, a, b = map(int, args.split(","))
            signatures.append(tuple(sorted((tier(a), tier(b)))))
    result = {"665 control": analyse(control, signatures, {"control": identity})["control"]}
    assert all(r["required"] <= r["budget"] for r in result["665 control"])

    # One retained wedge and one target of rank six, with unit quotient dimension.
    basis = greedy({(64, 128)}, (), False)
    matrix = [a ^ b ^ c for a, b, c in zip(
        matrix_rows(reduce_form(1, basis), 2), matrix_rows(4, 8), matrix_rows(16, 32)
    )]
    ext = span([wedge(64, 128)])
    assert insert(dict(ext), wedge(1, 2) ^ wedge(4, 8) ^ wedge(16, 32))
    assert len(span(matrix)) == 6

    saved = json.loads((PRIOR / "relabel.json").read_text())
    cover = json.loads((PRIOR / "cover.json").read_text())
    searched = json.loads((OLD / "quotient_relabels.json").read_text())
    for path in sorted(ANCHORS.glob("anchor-*.json")):
        data = json.loads(path.read_text())
        signatures = [tuple(sorted((tier(a), tier(b)))) for _, a, b in data["products"]]
        name = f"{path.stem} retimed"
        labelings = {name: identity, name + " quotient-search labels": searched[path.stem]["labels"]}
        if name in saved:
            labelings[name + " relabeled"] = saved[name]["labels"]
        if name in cover and cover[name][0] == "feasible":
            blocks = cover[name][1]
            labels = [x for a, _ in blocks for x in a] + [x for _, b in blocks for x in b]
            if sorted(labels) == identity:
                labelings[name + " cover"] = labels
        result.update(analyse(stage_events(data, "retimed"), signatures, labelings))
    for name, cuts in result.items():
        stronger = [r for r in cuts if r["required"] > r["quotient"]]
        both = [r for r in stronger if r["required"] > r["budget"]]
        print(name, "cuts", len(cuts), "stronger", len(stronger), "stronger-and-rejects", len(both),
              "max deficits", max(r["quotient"]-r["budget"] for r in cuts),
              max(r["required"]-r["budget"] for r in cuts), file=sys.stderr)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
