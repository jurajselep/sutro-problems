"""Probe rank and linear windows on the same physical port chronology."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
from random import Random

from joint_resident import load_ir, solve, tier

HERE = Path(__file__).resolve().parent
ARCHIVE = next(HERE.parent.parent.glob("attempt_0323_*/work/traces448.json"))


def tier_envelope(events):
    bounds = [0] * 10
    for op, dst, ports, *_ in events:
        band = tier(dst)
        weight = 1 if op == "mul" else min(4, sum(bounds[tier(a)] for a in ports))
        bounds[band] = weight if band == 1 else max(weight, bounds[band])
    return bounds


def candidate_orders(record, rng):
    events = record["events"]
    size = len(events)
    # Move one instruction within the last 45 slots, preserving all op and
    # read-tier counts. Adjacent swaps were tested by the parent.
    cut = max(0, size - 45)
    proposals = list(combinations(range(cut, size), 2))
    rng.shuffle(proposals)
    seen = set()
    for left, right in proposals:
        for src, dst in [(left, right), (right, left)]:
            order = list(range(size))
            order.insert(dst, order.pop(src))
            changed = tuple(tuple([events[i][0], tier(events[i][1]), tuple(map(tier, events[i][2]))]) for i in order)
            if changed in seen:
                continue
            seen.add(changed)
            new_events = [events[i] for i in order]
            envelopes = tier_envelope(new_events)
            if all(envelopes[tier(a)] >= 4 for a in record["exits"]):
                yield (src, dst), dict(record, events=new_events)


def main():
    control = load_ir(HERE.parent / "candidate/best_4x4.ir")
    # In the control, fix the concrete last writes as the exit producers.
    control["fixed_finals"] = sorted(
        max(i for i, event in enumerate(control["events"]) if event[1] == a)
        for a in control["exits"]
    )
    for joined in (False, True):
        status = solve(control, seconds=16, joined=joined)["status"]
        print(f"665 control joined={joined}: {status}", flush=True)
    rows = json.loads(ARCHIVE.read_text())["paths"]
    rng = Random(466)
    results = []
    for index, row in enumerate(rows):
        variants = list(candidate_orders(row, rng))
        record = {"row": index, "envelope_passes": len(variants), "checks": []}
        # Keep a mix of fixed skeletons and fresh permutations for ablation.
        for move, probe in [(None, row), *variants[:3]]:
            baseline = solve(probe, seconds=2)["status"]
            joined = solve(probe, seconds=2, joined=True)["status"]
            record["checks"].append([move, baseline, joined])
        print(record, flush=True)
        results.append(record)
    print(Counter((base, joint) for item in results for _, base, joint in item["checks"]))
    (HERE / "joint-integer.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
