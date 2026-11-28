"""Measure square-only slack on cuts where the diagonal changes the result."""
from itertools import combinations_with_replacement
import json

from square_probe import ANCHORS, OLD, PRIOR, ROOT, SHIFT, build_cuts, insert, outputs, quotient, stage_events, tier


def live_square_directions(data):
    """All squares of parity directions appearing at any saved linear stage."""
    state = {address: 1 << (address - 1) for address in range(1, 33)}
    directions = set(state.values())
    for op, dst, *src in data["ops"]:
        if op == "cancel":
            state[dst] = 1 << (32 + src[0])
        elif op == "copy":
            state[dst] = state[src[0]]
        else:
            assert op == "add"
            state[dst] = state[src[0]] ^ state[src[1]]
        directions.add(state[dst])
    return sorted(value << SHIFT for value in directions if value)


def residue(vector, rows):
    for pivot, row in rows:
        if vector >> pivot & 1:
            vector ^= row
    return vector


def slack_ranks(sym, targets, pure_squares):
    # Evaluate the quotient in a common residual space before enumerating squares.
    rows = sorted(sym.items(), reverse=True)
    target_residues = [residue(t, rows) for t in targets]
    squares = sorted({residue(s, rows) for s in pure_squares} - {0})
    slack_ranks = []
    for budget in range(3):
        best = quotient({}, target_residues)
        witness = ()
        for additions in combinations_with_replacement(squares + [0], budget):
            basis = {}
            for square in additions:
                insert(basis, square)
            rank = quotient(basis, target_residues)
            if rank < best:
                best, witness = rank, additions
        slack_ranks.append(dict(rank=best, witness_residues=[hex(v) for v in witness]))
    return slack_ranks


def main():
    baseline = json.loads((ROOT / "work/square.json").read_text())
    recorded = json.loads((PRIOR / "relabel.json").read_text())
    optimized = json.loads((OLD / "quotient_relabels.json").read_text())
    results = {}
    for name, case in baseline.items():
        stronger = [row for row in case if row["symmetric_deficit"] > row["exterior_deficit"]]
        if not stronger:
            continue
        anchor = name.split()[0]
        data = json.loads((ANCHORS / f"{anchor}.json").read_text())
        if name.endswith("cover"):
            _, blocks, *_ = json.loads((PRIOR / "cover.json").read_text())[f"{anchor} retimed"]
            labels = [a[i] for i in range(4) for a, _ in blocks] + [j for _, b in blocks for j in b]
        elif name.endswith("quotient-search labels"):
            labels = optimized[anchor]["labels"]
        else:
            assert name.endswith("relabeled")
            labels = recorded[f"{anchor} retimed"]["labels"]
        targets = outputs(labels)
        signatures = [tuple(sorted((tier(a), tier(b)))) for _, a, b in data["products"]]
        cuts = build_cuts(stage_events(data, "retimed"), signatures)
        by_signature = {omitted: (outside, ext, sym) for omitted, outside, ext, sym in cuts}
        result = []
        for row in stronger:
            outside, ext, sym = by_signature[tuple(map(tuple, row["omitted"]))]
            ranks = slack_ranks(sym, targets, live_square_directions(data))
            exterior_rank = quotient(ext, targets)
            symmetric_rank = quotient(sym, targets)
            assert ranks[0]["rank"] == symmetric_rank
            assert all(max(exterior_rank, symmetric_rank - k) <= r["rank"]
                       for k, r in enumerate(ranks))
            result.append(dict(omitted=row["omitted"], outside=outside, exterior=exterior_rank,
                               ranks=ranks))
            print(name, row["omitted"], "outside", outside, "exterior", exterior_rank,
                  "symmetric with 0/1/2 squares", [r["rank"] for r in ranks])
        results[name] = result
    anchor168 = next(row for row in results["anchor-168 retimed quotient-search labels"]
                     if row["outside"] == 9)
    anchor176 = next(row for row in results["anchor-176 retimed cover"]
                     if row["outside"] == 0)
    assert [r["rank"] for r in anchor168["ranks"]] == [12, 12, 11]
    assert [r["rank"] for r in anchor176["ranks"]] == [15, 14, 13]
    (ROOT / "work/square_slack.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
