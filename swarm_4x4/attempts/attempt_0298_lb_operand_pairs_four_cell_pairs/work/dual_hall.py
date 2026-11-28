"""Relabeling-invariant Hall probe using all weight-one and weight-two dual cuts."""
from itertools import combinations
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[3]
FRONTIER = next(ROOT.glob("attempts/attempt_0237_*/work/frontier448.txt"))
ANCHORS = next(ROOT.glob("attempts/attempt_0227_*/work/anchor-168.json")).parent
DUALS = [(1 << i,) for i in range(32)] + [(1 << i, 1 << j) for i, j in combinations(range(32), 2)]


def replay(ops):
    mem = {i + 1: 1 << i for i in range(32)}
    yield mem.copy()
    for kind, dst, *src in ops:
        if kind == "copy":
            mem[dst] = mem[src[0]]
        elif kind in ("add", "sub"):
            mem[dst] = mem[src[0]] ^ mem[src[1]]
        else:
            assert kind == "cancel"
            mem[dst] = 1 << (32 + src[0])
        yield mem.copy()


def cuts(masks, maximum_degree):
    for parts in DUALS:
        w = sum(parts)
        neighbors = [u for u in masks if (w & u).bit_count() % 2]
        capacity = sum(maximum_degree(u) for u in neighbors)
        if capacity < 4:
            yield ([p.bit_length() - 1 for p in parts], capacity)


def main():
    for file in sorted(ANCHORS.glob("anchor-*.json")):
        data = json.loads(file.read_text())
        assert data["row"][0] == 0
        directions = set().union(*(mem.values() for mem in replay(data["ops"])))
        failures = list(cuts(directions, lambda _: 3))
        counts = [sum(len(w) == k for w, _ in failures) for k in (1, 2)]
        print(file.stem, counts, failures)


if __name__ == "__main__":
    main()
