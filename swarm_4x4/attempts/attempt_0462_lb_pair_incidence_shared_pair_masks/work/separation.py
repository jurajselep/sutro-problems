"""Find rank-bound separation by exact DP on split four-cycle spreads."""
from itertools import combinations
import json

from block_probe import ROOT, adjacency, blocks, gf_mul, inspect, rank


def all_spreads():
    planes = sorted({tuple(sorted((a, b, a ^ b))) for a, b in combinations(range(1, 16), 2)})
    return [spread for spread in combinations(planes, 5)
            if len({tag for plane in spread for tag in plane}) == 15]


def cycle(plane, split):
    a, b, c = plane
    edges = [(0, 1, a), (1, 2, b), (2, 3, a), (3, 0, c)]
    if split is None:
        return edges
    u, v, tag = edges[split]
    edges[split] = (4, v, tag)
    return edges


def options(plane, right):
    fields = (1, 2, 4, 8)
    for split in (None, 0, 1, 2, 3):
        edges = cycle(plane, split)
        forms = adjacency(edges, 4 + (split is not None))
        yield (int(split is not None), rank(blocks(forms, fields, fields)) // 4,
               rank(blocks(forms, fields[:3], right)), edges)


def best_blocks(planes, table, splits):
    states = {(0, 0): (0, [])}
    spectral_bound = 24 + 2 * splits
    for plane in planes:
        new = {}
        for (used, spectral), (block, witness) in states.items():
            for extra, scalar, truncated, edges in table[plane]:
                key = (used + extra, spectral + scalar)
                if key[0] > splits or key[1] > spectral_bound:
                    continue
                candidate = block + truncated
                if key not in new or candidate > new[key][0]:
                    new[key] = (candidate, witness + [edges])
        states = new
    return max((value for (used, _), value in states.items() if used == splits),
               key=lambda value: value[0], default=(0, []))


def main():
    spreads = all_spreads()
    assert len(spreads) == 56
    best = {s: (0, []) for s in range(5)}
    for scale in range(1, 16):
        right = [gf_mul(scale, x) for x in (1, 2, 4)]
        table = {plane: list(options(plane, right)) for spread in spreads for plane in spread}
        for parity, pair in enumerate(combinations(spreads, 2)):
            if parity % 4 != 0:
                continue
            for splits in range(5):
                candidate = best_blocks(pair[0] + pair[1], table, splits)
                if candidate[0] > best[splits][0]:
                    best[splits] = candidate
        print("scale", scale, [v[0] for v in best.values()], flush=True)
    results = []
    for splits, (_, components) in best.items():
        edges = []
        size = 0
        for component in components:
            edges.extend((u + size, v + size, tag) for u, v, tag in component)
            size += max(max(u, v) for u, v, _ in component) + 1
        if not edges:
            continue
        result = inspect(f"spread pair, {splits} splits", adjacency(edges, size))
        assert result["binary_rank_min"] >= 32
        assert result["scalar_rank"] <= result["scalar_bound"]
        result["edges"] = edges
        results.append(result)
    (ROOT / "work/separation_results.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
