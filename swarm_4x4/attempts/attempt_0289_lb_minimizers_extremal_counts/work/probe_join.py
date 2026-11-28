"""Integer quotient/tag budgets on archived traces and same-edge inverse controls."""
import importlib.util
import json
from collections import Counter
from pathlib import Path
import sys

from z3 import Int, SolverFor, Sum, sat

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
sys.dont_write_bytecode = True


def load(number, module):
    source = next(SWARM.glob(f"attempts/attempt_{number}_*/work/{module}.py"))
    spec = importlib.util.spec_from_file_location(module, source)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


ext = load("0273", "exterior_probe")
inv = load("0275", "probe")


def remainder(pivots, word):
    for i in sorted(pivots, reverse=True):
        if word >> i & 1:
            word ^= pivots[i]
    return word


def character_targets(outputs, target_rows):
    return {
        f: sum(outputs[4 * i + j] for i in range(4) for j in range(4)
               if target_rows[f][4 * i] >> (16 + j) & 1)
        for f in range(1, 16)
    }


def sig(a, b):
    return tuple(sorted((ext.tier(a), ext.tier(b))))


def budget_model(events, signatures, outputs, target_rows, use_quotient):
    capacity = Counter(signatures)
    classes = tuple(sorted(capacity))
    possible = {c: set() for c in classes}
    for c, options in zip(signatures, events, strict=True):
        possible[c].update(ext.wedge(u, v) for u, v in options)
    targets = character_targets(outputs, target_rows)
    solver = SolverFor("QF_LIA")
    solver.set(timeout=5000)
    quantities = {c: [Int(f"n_{c[0]}_{c[1]}_{t}") for t in range(16)]
                  for c in classes}
    for c, counts in quantities.items():
        solver.add(*(n >= 0 for n in counts), Sum(counts) == capacity[c])
    for f in targets:
        solver.add(Sum([n for c in classes for tag, n in enumerate(quantities[c])
                        if inv.dot(f, tag)]) >= 16)

    max_deficit = None
    separating_cuts = 0
    for mask in range(1 << len(classes)):
        kept = [c for i, c in enumerate(classes) if mask >> i & 1]
        outside = tuple(c for c in classes if c not in kept)
        pivots = {}
        for c in kept:
            for word in possible[c]:
                ext.insert(pivots, word)
        residual = {f: remainder(pivots, q) for f, q in targets.items()}
        quotient = sum(ext.insert(pivots, q) for q in outputs)
        deficit = quotient - sum(capacity[c] for c in outside)
        max_deficit = deficit if max_deficit is None else max(max_deficit, deficit)
        if not use_quotient:
            continue
        solver.add(Sum([n for c in outside for n in quantities[c]]) >= quotient)
        for f, q in residual.items():
            if q:
                separating_cuts += 1
                solver.add(Sum([n for c in outside for tag, n in enumerate(quantities[c])
                                if inv.dot(f, tag)]) >= 1)
    state = solver.check()
    return str(state), max_deficit, separating_cuts


def frozen_controls(target_rows):
    path = WORK.parent / "candidate/best_4x4.ir"
    trace = ext.physical_control(path)
    all_edges = []
    for ((u, v),) in trace:
        assert u.bit_count() == v.bit_count() == 1
        a, b = sorted((u.bit_length()-1, v.bit_length()-1))
        tag = sum(((target_rows[1 << k][a] >> b) & 1) << k for k in range(4))
        all_edges.append((a, b, tag))
    assert len(all_edges) == 64 and len(set(all_edges)) == 64

    outputs = ext.outputs(list(range(32)))
    for mode in ("frozen", "retag-one-block", "swap-cross-block-inputs"):
        edges = []
        for a, b, t in all_edges:
            if mode == "retag-one-block" and a % 4 == 0:
                t = (((t & 1) << 1) | ((t & 2) >> 1) | (t & 12))
            if mode == "swap-cross-block-inputs":
                a = {0: 1, 1: 0}.get(a, a)
            edges.append((a, b, t))
        events = [((1 << a, 1 << b),) for a, b, _ in edges]
        signatures = [(0, 0)] * len(events)
        result = ext.analyse(events, outputs, signatures)
        image = inv.check(mode, inv.graph_matrices(edges, 32))
        q = result["strongest"]["deficit"] <= 0
        shared = image["summary"]["violated"] == 0
        print(mode, "quotient", q, "inverse", shared, "joint", q and shared)
        yield q, shared


def main():
    target_rows = inv.classical()
    assert list(frozen_controls(target_rows)) == [(True, True), (True, False), (False, True)]
    anchors = next(SWARM.glob("attempts/attempt_0227_*/work"))
    relabels = json.loads(next(SWARM.glob("attempts/attempt_0273_*/work/quotient_relabels.json")).read_text())
    for source in sorted(anchors.glob("anchor-*.json")):
        data = json.loads(source.read_text())
        signatures = [sig(a, b) for _, a, b in data["products"]]
        events = ext.stage_events(data, "retimed")
        labels = relabels[source.stem]["labels"]
        print(source.stem, "recorded row", data["row"])
        for label_name, label_order in (("recorded", list(range(32))), ("relabel", labels)):
            goal = ext.outputs(label_order)
            base = budget_model(events, signatures, goal, target_rows, False)
            joined = budget_model(events, signatures, goal, target_rows, True)
            print(label_name, "counts only", base[0], "with quotient and tag separation", joined)
            assert base[0] == str(sat)


if __name__ == "__main__":
    main()
