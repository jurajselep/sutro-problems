"""Exact projected option support for one or two physical events."""
from itertools import combinations, product
from functools import lru_cache
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(next(ROOT.parent.glob("attempt_0461_*/work"))))
from compare import all_labelings
from isotropic_probe import ANCHORS, insert, outputs, physical_control, reduce_form, stage_events, wedge


@lru_cache(None)
def domain(options):
    return frozenset({0, *(wedge(a, b) for a, b in options)})


def span(vectors):
    basis = {}
    for v in vectors:
        insert(basis, v)
    return sorted(basis.items(), reverse=True)


def prune(events, targets, width):
    ds = [domain(tuple(options)) for options in events]
    basis = span(set().union(*ds))
    if any(reduce_form(v, basis) for v in targets):
        return "full-span", 0, None
    deleted = 0
    while True:
        before = deleted
        for size in range(1, width + 1):
            for inside in combinations(range(len(ds)), size):
                outside = set().union(*(d for i, d in enumerate(ds) if i not in inside))
                basis = span(outside)
                missing = {reduce_form(v, basis) for v in targets} - {0}
                if not missing:
                    continue  # all choices extend by setting selected output tags to zero
                if len(span(missing)) > size:
                    return "local-rank", deleted, inside
                residue = [{v: reduce_form(v, basis) for v in ds[i]} for i in inside]
                supported = [set() for _ in inside]
                for choice in product(*(set(r.values()) for r in residue)):
                    available = {0, *choice}
                    if size == 2:
                        available.add(choice[0] ^ choice[1])
                    if missing <= available:
                        for keep, v in zip(supported, choice):
                            keep.add(v)
                for i, r, keep in zip(inside, residue, supported):
                    new = frozenset(v for v in ds[i] if r[v] in keep)
                    deleted += len(ds[i]) - len(new)
                    ds[i] = new
                    if not new:
                        return "local-membership", deleted, inside
        if before == deleted:
            return "survives", deleted, None


def main():
    control = physical_control(ROOT / "candidate/best_4x4.ir")
    result = {"665 control": prune(control, outputs(list(range(32))), 2)}
    assert result["665 control"][0] == "survives"
    print("665 control", result["665 control"], flush=True)
    for path in sorted(ANCHORS.glob("anchor-*.json")):
        data = json.loads(path.read_text())
        events = stage_events(data, "retimed")
        for name, labels in all_labelings(path).items():
            result[name] = prune(events, outputs(labels), 2)
            print(name, result[name], flush=True)
    (ROOT / "work/event_prune.json").write_text(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
