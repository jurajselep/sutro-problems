"""Allow all retimed product tier classes on each saved linear trace."""
from itertools import combinations_with_replacement
import json

from z3 import BoolVal, Int, Optimize, SolverFor, Sum, sat

from probe_join import SWARM, ext, inv, sig, remainder, character_targets

REPRESENTATIVE = (1, 5, 10)


def run(source, labels, target_rows):
    trace = json.loads(source.read_text())
    observed = [sig(a, b) for _, a, b in trace["products"]]
    amount = len(observed)
    expensive4 = sum(sum(t > 0 for t in c) for c in observed)
    expensive9 = sum(sum(t > 1 for t in c) for c in observed)
    assert amount == trace["row"][7] and expensive4 <= trace["row"][4]
    classes = tuple(combinations_with_replacement(range(3), 2))
    trace["products"] = [(0, REPRESENTATIVE[x], REPRESENTATIVE[y]) for x, y in classes]
    options = ext.stage_events(trace, "retimed")
    assert len(options) == len(classes)
    pivots_by_class = []
    for pairs in options:
        pivots = {}
        for a, b in pairs:
            ext.insert(pivots, ext.wedge(a, b))
        pivots_by_class.append(tuple(pivots.values()))
    outputs = ext.outputs(labels)
    targets = character_targets(outputs, target_rows)
    tag_counts = [[Int(f"n_{i}_{tag}") for tag in range(16)] for i in range(len(classes))]
    class_counts = [Sum(row) for row in tag_counts]
    base = SolverFor("QF_LIA")
    base.set(timeout=5000)
    base.add(*(n >= 0 for row in tag_counts for n in row), Sum(class_counts) == amount)
    r4 = Sum([count * sum(t > 0 for t in c) for count, c in zip(class_counts, classes)])
    r9 = Sum([count * sum(t > 1 for t in c) for count, c in zip(class_counts, classes)])
    for f in targets:
        base.add(Sum([n for row in tag_counts for tag, n in enumerate(row) if inv.dot(f, tag)]) >= 16)
    simple_floor = {}
    separators = []
    for mask in range(1 << len(classes)):
        kept = {i for i in range(len(classes)) if mask >> i & 1}
        outside = set(range(len(classes))) - kept
        basis = {}
        for i in kept:
            for word in pivots_by_class[i]:
                ext.insert(basis, word)
        for f, target in targets.items():
            if remainder(basis, target):
                separators.append(
                    Sum([n for i in outside for tag, n in enumerate(tag_counts[i]) if inv.dot(f, tag)]) >= 1
                )
        rank = sum(ext.insert(basis, output) for output in outputs)
        base.add(Sum([class_counts[i] for i in outside]) >= rank)
        for tier in (0, 1):
            if kept == {i for i, c in enumerate(classes) if max(c) <= tier}:
                simple_floor[tier] = rank
    base.push()
    base.add(r4 == expensive4, r9 == expensive9)
    initial = base.check()
    base.add(*separators)
    final = base.check()
    witness = None
    if final == sat:
        model = base.model()
        assert all(str(model.eval(h)) == "True" for h in base.assertions())
        witness = [model.eval(n).as_long() for n in class_counts]
    base.pop()
    base.add(*separators)

    def optimum(goal, constraint):
        opt = Optimize()
        opt.set(timeout=5000)
        opt.add(*base.assertions(), constraint)
        bound = opt.minimize(goal)
        state = opt.check()
        if state != sat:
            return str(state)
        assert bound.lower() == bound.upper()
        return opt.model().eval(goal).as_long()

    minima = (optimum(r4, r9 <= expensive9), optimum(r9, r4 <= expensive4))
    unconditional = (optimum(r4, BoolVal(True)), optimum(r9, BoolVal(True)))
    floor = (simple_floor[0], simple_floor[1])
    assert all(not isinstance(bound, int) or bound >= low
               for bound, low in zip(unconditional, floor, strict=True))
    return dict(
        recorded=(expensive4, expensive9),
        quotient=str(initial),
        with_tags=str(final),
        witness=witness,
        minima_with_other_cap=minima,
        independent_minima=unconditional,
        single_quotient_floor=floor,
    )


def main():
    anchors = next(SWARM.glob("attempts/attempt_0227_*/work"))
    relabels = json.loads(next(SWARM.glob("attempts/attempt_0273_*/work/quotient_relabels.json")).read_text())
    targets = inv.classical()
    for source in sorted(anchors.glob("anchor-*.json")):
        for name, labels in (("recorded", list(range(32))),
                             ("relabel", relabels[source.stem]["labels"])):
            print(source.stem, name, run(source, labels, targets), flush=True)


if __name__ == "__main__":
    main()
