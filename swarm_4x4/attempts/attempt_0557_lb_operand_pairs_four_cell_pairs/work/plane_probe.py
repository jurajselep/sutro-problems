"""Check image containment in the sampled restrictions of the retimed archive."""
from collections import Counter
from pathlib import Path
import json
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
PRIOR = next(ROOT.parent.glob("attempt_0461_*/work"))
sys.path.insert(0, str(PRIOR))
from compare import all_labelings
from isotropic_probe import (
    ANCHORS, CHARACTERS, DIM, character_rows, greedy, matrix_rows, physical_control,
    reduce_form, span, stage_events, support, tier, wedge,
)


def eligible(events, image):
    vectors = {v for event in events for pair in event for v in pair}
    inside = {v for v in vectors if not reduce_form(v, image)}
    return [i for i, event in enumerate(events)
            if any(a and b and a != b and a in inside and b in inside for a, b in event)]


def chars(rows, exhaustive):
    packed = [sum(row << (DIM * i) for i, row in enumerate(matrix)) for matrix in rows]
    if exhaustive:
        matrix = 0
        for i in range(1, 1 << 16):
            matrix ^= packed[(i & -i).bit_length() - 1]
            yield i ^ (i >> 1), matrix
    else:
        for character in CHARACTERS:
            matrix = 0
            for i in support(character):
                matrix ^= packed[i]
            yield character, matrix


def scan(events, signatures, labels, old_rows, exhaustive=False):
    counts = Counter()
    exclusions = []
    for cut in old_rows:
        omitted = set(map(tuple, cut["omitted"]))
        outside = [event for event, s in zip(events, signatures, strict=True) if s in omitted]
        budget = len(outside)
        assert budget == cut["budget"]
        if not budget or max(cut["quotient"], cut["required"]) > budget:
            continue
        pairs = set().union(*(event for event,s in zip(events,signatures) if s not in omitted))
        seeds = [(), (1 << 32, 1 << 33)]
        seeds += [tuple(1 << i for i in range(n)) for n in (4, 9)]
        for signature in sorted(set(signatures) - omitted):
            pool = set().union(*(event for event,s in zip(events,signatures) if s == signature))
            seeds.extend(tuple(sorted({p[i] for p in pool})) for i in (0,1))
        kills = sorted({greedy(pairs, s, tie) for s in seeds for tie in (False, True)})
        assert len(kills) == cut["candidates"]
        counts["cuts"] += 1
        for kill in kills:
            if 2 * budget > DIM - len(kill):
                continue
            counts["restrictions"] += 1
            projected = [set((reduce_form(a, kill), reduce_form(b, kill)) for a,b in opts)
                         for opts in outside]
            for character, packed in chars(character_rows(labels, kill), exhaustive):
                mask = (1 << DIM) - 1
                image = span((packed >> (DIM*i)) & mask for i in range(DIM))
                if len(image) > 2 * budget:
                    counts["new_rank"] += 1
                    break
                if len(image) != 2 * budget:
                    continue
                counts["tight_characters"] += 1
                hits = eligible(projected, image)
                if len(hits) < budget:
                    exclusions.append(dict(omitted=cut["omitted"], character=character,
                                           budget=budget, eligible=hits, rank=len(image),
                                           killing_forms=[row for _,row in kill]))
                    break
            else:
                continue
            break
    return dict(counts), exclusions


def main():
    target = wedge(1, 2) ^ wedge(4, 8)
    events = [{(1, 2), (4, 8)}, {(1, 16)}]
    assert not reduce_form(target, span(wedge(a, b) for opts in events for a, b in opts))
    image = span(a ^ b for a, b in zip(matrix_rows(1, 2), matrix_rows(4, 8)))
    assert len(image) == 4 and eligible(events, image) == [0]

    old = json.loads((PRIOR / "isotropic.json").read_text())
    cases = {}
    control = ROOT / "candidate/best_4x4.ir"
    sigs = [tuple(sorted(map(tier, map(int, line.split()[1].split(",")[1:]))))
            for line in control.read_text().splitlines() if line.startswith("mul ")]
    cases["665 control"] = (physical_control(control), sigs, list(range(32)))
    for path in sorted(ANCHORS.glob("anchor-*.json")):
        data = json.loads(path.read_text())
        signatures = [tuple(sorted((tier(a),tier(b)))) for _,a,b in data["products"]]
        opts = stage_events(data, "retimed")
        for name, labels in all_labelings(path).items():
            cases[name] = opts, signatures, labels

    exhaustive = "--exhaustive" in sys.argv
    result = {}
    for name, (opts, signatures, labels) in cases.items():
        if exhaustive and name == "665 control":
            continue
        if exhaustive and len(sys.argv) > 2 and sys.argv[2] not in name:
            continue
        result[name] = scan(opts, signatures, labels, old[name], exhaustive)
        print(name, result[name], flush=True)
    assert exhaustive or not result["665 control"][1]
    (ROOT / ("work/planes_all.json" if exhaustive else "work/planes.json")).write_text(
        json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
