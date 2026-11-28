"""Check image containment in the sampled restrictions of the retimed archive."""
from argparse import ArgumentParser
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


def compatible_lines(events, image):
    """Index each event's nonzero options by their outside-image line."""
    event_lines = []
    for event in events:
        lines = {}
        for a, b in sorted(event):
            if not a or not b or a == b:
                continue
            x, y = reduce_form(a, image), reduce_form(b, image)
            if x and y and x != y:
                continue
            lines.setdefault(x or y, []).append((a, b))
        event_lines.append(lines)
    return event_lines

def line_capacity(events, image):
    event_lines = compatible_lines(events, image)
    zero = sum(0 in lines for lines in event_lines)
    counts = Counter(line for lines in event_lines if 0 not in lines for line in lines)
    return zero, zero + max(counts.values(), default=0)

def candidate_forms(events, image, r, budget, exact=False):
    """Obtain wedge spans for lines with enough events and operand directions."""
    event_lines = compatible_lines(events, image)
    lines = {0}
    if budget > r:
        lines.update(line for options in event_lines for line in options)
    has_capacity = has_image = False
    forms = []
    for line in sorted(lines):
        options = [event.get(0, []) + (event.get(line, []) if line else [])
                   for event in event_lines]
        if sum(map(bool, options)) < r + bool(line):
            continue
        has_capacity = True
        pairs = set().union(*options)
        generated = span(v for pair in sorted(pairs) for v in pair)
        if any(reduce_form(row, generated) for _, row in image):
            continue
        has_image = True
        basis = span(wedge(a, b) for a, b in sorted(pairs))
        exact_sums = None
        if exact and budget <= 3:
            domains = [{0, *(wedge(a, b) for a, b in options)} for options in options]
            exact_sums = meet_in_middle(domains)
        forms.append((basis, exact_sums))
    return has_capacity, has_image, forms


def meet_in_middle(domains):
    sides = []
    middle = len(domains) // 2
    for group in (domains[:middle], domains[middle:]):
        totals = {0}
        for domain in group:
            totals = {a ^ b for a in totals for b in domain}
        sides.append(totals)
    return sorted(sides, key=len)


def has_exact_sum(target, exact_sums):
    left, right = exact_sums
    return any(target ^ partial in right for partial in left)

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

def scan(events, signatures, labels, old_rows, exhaustive, refine, slack, exact):
    counts = Counter()
    exclusions = []
    for cut in old_rows:
        omitted = set(map(tuple, cut["omitted"]))
        outside = [event for event, s in zip(events, signatures, strict=True) if s in omitted]
        budget = len(outside)
        assert budget == cut["budget"]
        if not budget or max(cut["quotient"], cut["required"]) > budget:
            continue
        pairs = set().union(*(event for event, s in zip(events, signatures) if s not in omitted))
        seeds = [(), (1 << 32, 1 << 33)]
        seeds += [tuple(1 << i for i in range(n)) for n in (4, 9)]
        for signature in sorted(set(signatures) - omitted):
            pool = set().union(*(event for event, s in zip(events, signatures) if s == signature))
            seeds.extend(tuple(sorted({p[i] for p in pool})) for i in (0, 1))
        kills = sorted({greedy(pairs, s, tie) for s in seeds for tie in (False, True)})
        assert len(kills) == cut["candidates"]
        counts["cuts"] += 1
        for kill in kills:
            if 2 * (budget - slack) > DIM - len(kill):
                continue
            counts["restrictions"] += 1
            projected = [set((reduce_form(a, kill), reduce_form(b, kill)) for a, b in opts)
                         for opts in outside]
            cache = {}
            for character, packed in chars(character_rows(labels, kill), exhaustive):
                mask = (1 << DIM) - 1
                image = span((packed >> (DIM*i)) & mask for i in range(DIM))
                assert len(image) % 2 == 0
                if len(image) > 2 * budget:
                    counts["new_rank"] += 1
                    break
                if len(image) < 2 * (budget - slack) or not image:
                    continue
                r = len(image) // 2
                counts[f"slack_{budget-r}_characters"] += 1
                image_key = tuple((pivot, reduce_form(row, image[j + 1:]))
                                  for j, (pivot, row) in enumerate(image))
                if image_key not in cache:
                    proper = any(reduce_form(v, image_key) for event in projected
                                 for pair in event if pair[0] and pair[1] and pair[0] != pair[1]
                                 for v in pair)
                    if refine:
                        checks = candidate_forms(projected, image_key, r, budget, exact)
                    else:
                        plane, line = line_capacity(projected, image_key)
                        checks = (plane >= r or (budget > r and line >= r + 1), True, [])
                    cache[image_key] = proper, checks
                proper, (cap_ok, image_ok, forms) = cache[image_key]
                if proper:
                    counts["proper_image"] += 1
                reason = None
                if not cap_ok:
                    reason = "event-count"
                elif not image_ok:
                    reason = "operand-span"
                elif refine:
                    # i,j coefficients of the alternating matrix are its wedge coordinates.
                    target = wedge_coordinates(packed)
                    viable = [sums for basis, sums in forms if not reduce_form(target, basis)]
                    if not viable:
                        reason = "wedge-span"
                    elif exact and budget <= 3:
                        counts["exact_sum_checks"] += 1
                        if not any(has_exact_sum(target, sums) for sums in viable):
                            reason = "one-choice-per-event"
                if reason:
                    exclusions.append(dict(omitted=cut["omitted"], character=character,
                                           budget=budget, reason=reason, rank=len(image),
                                           killing_forms=[row for _,row in kill]))
                    break
            else:
                continue
            break
    return dict(counts), exclusions


def wedge_coordinates(matrix):
    value = 0
    for i in range(DIM):
        row = (matrix >> (DIM*i)) & ((1 << DIM) - 1)
        for j in support(row >> (i+1)):
            value ^= wedge(1 << i, 1 << (j+i+1))
    return value

def controls():
    target = wedge(1, 2) ^ wedge(4, 8)
    events = [{(1, 2), (4, 8)}, {(1, 16)}]
    image_rows = [a ^ b for a, b in zip(matrix_rows(1, 2), matrix_rows(4, 8), strict=True)]
    packed = sum(row << (DIM * i) for i, row in enumerate(image_rows))
    image = span(image_rows)
    assert wedge_coordinates(packed) == target
    assert not reduce_form(target, span(wedge(a, b) for opts in events for a, b in opts))
    assert len(image) == 4
    assert line_capacity(events, image) == (1, 2)
    assert line_capacity(events + [{(2, 32)}], image) == (1, 2)
    assert line_capacity(events + [{(2, 16)}], image) == (1, 3)
    assert not candidate_forms(events, image, 2, 2)[0]
    assert not candidate_forms(events + [{(2, 32)}], image, 2, 3)[0]
    # Both mixed planes project to the same line. Their outside components cancel.
    valid = [{(1, 16)}, {(1, 18)}, {(4, 8)}]
    cap_ok, image_ok, forms = candidate_forms(valid, image, 2, 3, exact=True)
    assert cap_ok and image_ok and any(has_exact_sum(target, sums) for _, sums in forms)
    assert not has_exact_sum(target, meet_in_middle([
        {0, wedge(1, 2), wedge(4, 8)}, {0, wedge(1, 16)}, {0, wedge(2, 16)}
    ]))

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--exhaustive", action="store_true")
    parser.add_argument("--refine", action="store_true")
    parser.add_argument("--exact", action="store_true")
    parser.add_argument("--slack", type=int, choices=(0, 1), default=1)
    parser.add_argument("--output", type=Path, default=ROOT / "work/operand_image.json")
    args = parser.parse_args()
    controls()
    old = json.loads((PRIOR / "isotropic.json").read_text())
    cases = {}
    control = ROOT / "candidate/best_4x4.ir"
    sigs = [tuple(sorted(map(tier, map(int, line.split()[1].split(",")[1:]))))
            for line in control.read_text().splitlines() if line.startswith("mul ")]
    cases["665 control"] = (physical_control(control), sigs, list(range(32)))
    for path in sorted(ANCHORS.glob("anchor-*.json")):
        data = json.loads(path.read_text())
        signatures = [tuple(sorted((tier(a), tier(b)))) for _, a, b in data["products"]]
        opts = stage_events(data, "retimed")
        for name, labels in all_labelings(path).items():
            cases[name] = opts, signatures, labels

    result = {}
    for name, (opts, signatures, labels) in cases.items():
        result[name] = scan(opts, signatures, labels, old[name], args.exhaustive,
                            args.refine or args.exact, args.slack, args.exact)
        print(name, result[name], flush=True)
    assert not result["665 control"][1]
    assert result["665 control"][0].get("new_rank", 0) == 0
    args.output.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
