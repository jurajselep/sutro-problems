"""Reallocate the parent's integer templates with a slow rank-six accumulator."""
from collections import Counter
from pathlib import Path
import json

import rank_template
from ranked_projection import classify, WORK, PARENT


def main():
    original = json.loads((PARENT / "traces448.json").read_text())["paths"]
    repaired = []
    for seeds in (3, 2, 1):
        outcomes = []
        for entry in original:
            row = tuple(entry["row"])
            if row[5] > 2:
                continue
            exits = tuple(entry["exits"])
            witness, error = rank_template.build(row, exits, seeds)
            if not witness:
                outcomes.append(error)
                continue
            events, inputs = witness
            observed, cost, masks, finals = rank_template.replay(events, inputs, exits)
            assert row == observed and cost == 448
            record = dict(row=row, inputs=inputs, exits=exits, events=events,
                          masks=masks, output_masks=finals, seeds=seeds)
            _, reads, spills = classify(record)
            last_read, _, producer = reads[-1]
            assert len(spills) == row[5] - (seeds > 1)
            if seeds > 1:
                assert events[producer][0] == "add"
                assert last_read > max(i for i, event in enumerate(events)
                                       if event[0] == "mul" and event[1] <= 4)
            repaired.append(record)
            outcomes.append(f"sat_Q4={row[5]}")
        print("seed products", seeds, Counter(outcomes), flush=True)
    (WORK / "repaired_traces.json").write_text(json.dumps(repaired) + "\n")


if __name__ == "__main__":
    main()
