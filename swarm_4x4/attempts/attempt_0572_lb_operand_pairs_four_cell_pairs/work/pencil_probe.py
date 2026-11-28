"""Exact common-choice screen on the saved small retimed tier cuts."""
from itertools import islice, product
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
PRIOR = next(ROOT.parent.glob("attempt_0461_*/work"))
sys.path.insert(0, str(PRIOR))
from compare import all_labelings
from isotropic_probe import ANCHORS, character_rows, greedy, physical_control, reduce_form
from isotropic_probe import span, stage_events, support, tier, wedge


def projected_pencil(labels, kill):
    return tuple(
        sum(wedge(1 << i, 1 << j)
            for i, row in enumerate(rows) for j in support(row) if i < j)
        for rows in character_rows(labels, kill)
    )


def exact(domains, target_basis, limit=None):
    if len(target_basis) > len(domains):
        return None, 0
    tuples = product(*domains)
    for count, choices in enumerate(islice(tuples, limit), 1):
        basis = span(choices)
        if all(reduce_form(row, basis) == 0 for _, row in target_basis):
            return choices, count
    return None, -count if next(tuples, None) is not None else count


def case(events, signatures, labels, cuts, extended, target_search):
    summary = []
    for cut in cuts:
        omitted = set(map(tuple, cut["omitted"]))
        outside = [event for event, sig in zip(events, signatures, strict=True) if sig in omitted]
        budget = len(outside)
        assert budget == cut["budget"]
        if not budget or (not extended and budget > 3):
            continue
        if max(cut["quotient"], cut["required"]) > budget:
            continue
        pools = {sig: set().union(*(event for event, s in zip(events, signatures) if s == sig))
                 for sig in sorted(set(signatures) - omitted)}
        pairs = set().union(*pools.values())
        seeds = [(), (1 << 32, 1 << 33)]
        seeds += [tuple(1 << i for i in range(n)) for n in (4, 9)]
        for pool in pools.values():
            seeds.extend(tuple(sorted({pair[i] for pair in pool})) for i in (0, 1))
        kills = sorted({greedy(pairs, seed, tie) for seed in seeds for tie in (False, True)})
        assert len(kills) == cut["candidates"]
        tested = []
        for kill in kills:
            targets = projected_pencil(labels, kill)
            target = span(targets)
            if not target:
                continue
            assert all(wedge(reduce_form(a, kill), reduce_form(b, kill)) == 0 for a, b in pairs)
            domains = [sorted({0, *(wedge(reduce_form(a, kill), reduce_form(b, kill))
                                    for a, b in event)}) for event in outside]
            if extended:
                # A nonzero option dominates the zero option for span inclusion.
                domains = [domain[1:] or domain for domain in domains]
            if target_search:
                from target_search import solve
                choice, nodes, complete = solve(
                    list(map(tuple, domains)), target, 300, span, reduce_form, support
                )
                checked = nodes if complete else -nodes
            else:
                choice, checked = exact(domains, target, 1000 if extended else None)
            if choice is not None:
                assert all(v in domain for v, domain in zip(choice, domains, strict=True))
                witness = span(choice)
                assert all(not reduce_form(row, witness) for _, row in target)
            scalar = None
            if choice is None and checked >= 0 and not extended and len(target) <= 8:
                scalar = {0}
                for _, row in target:
                    scalar |= {v ^ row for v in scalar}
                scalar = [v for v in sorted(scalar) if exact(domains, span([v]))[0] is None]
            tested.append(dict(kill=[row for _, row in kill], target_rank=len(target),
                               domains=list(map(len, domains)), checked=checked,
                               choice=choice, missing_scalar_targets=scalar))
        summary.append(dict(omitted=cut["omitted"], budget=budget, restrictions=len(kills),
                            nonzero=tested))
    return summary


def main():
    x, y, z = wedge(1, 2), wedge(1, 4), wedge(1, 8)
    domains = [(0, x, y, x ^ y), (0, z)]
    assert all(exact(domains, span([s]))[0] is not None for s in (x, y, x ^ y))
    assert exact(domains, span([x, y])) == (None, 8)
    assert exact([(0, x), (0, y)], span([x, y])) == ((x, y), 4)

    old = json.loads((PRIOR / "isotropic.json").read_text())
    control = ROOT / "candidate/best_4x4.ir"
    signatures = [tuple(sorted(map(tier, map(int, line.split()[1].split(",")[1:]))))
                  for line in control.read_text().splitlines() if line.startswith("mul ")]
    cases = {"665 control": (physical_control(control), signatures, list(range(32)))}
    for path in sorted(ANCHORS.glob("anchor-*.json")):
        data = json.loads(path.read_text())
        signatures = [tuple(sorted((tier(a), tier(b)))) for _, a, b in data["products"]]
        events = stage_events(data, "retimed")
        for name, labels in all_labelings(path).items():
            cases[name] = events, signatures, labels

    target_search = "--target-search" in sys.argv
    extended = target_search or "--extended" in sys.argv
    results = {}
    for name, args in cases.items():
        rows = results[name] = case(*args, old[name], extended, target_search)
        tested = [r for row in rows for r in row["nonzero"]]
        rejected = [r for r in tested if r["choice"] is None and r["checked"] >= 0]
        print(name, len(rows), sum(r["restrictions"] for r in rows), len(tested),
              len(rejected), sum(r["checked"] < 0 for r in tested), sum(abs(r["checked"]) for r in tested), flush=True)
        if name == "665 control":
            assert not rejected
    output = "pencil_search" if target_search else "pencil_extended" if extended else "pencil"
    (ROOT / "work" / f"{output}.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
