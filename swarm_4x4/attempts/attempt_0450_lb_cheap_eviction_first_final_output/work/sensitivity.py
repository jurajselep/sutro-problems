"""Compare capacity ablations and change the chronological tier skeleton."""
from collections import Counter
import json
from random import Random

from resident import HERE, solve

def main():
    files = HERE.parent.parent
    frozen = next(files.glob("attempt_0323_*/work/traces448.json"))
    previous = next(files.glob("attempt_0389_*/work/movable.json"))
    histories = json.loads(frozen.read_text())["paths"]
    tier_envelope = json.loads(previous.read_text())
    rng = Random(450)
    output = []
    for i, history in enumerate(histories):
        ceiling = solve(history, seconds=4, use_counts=False, maximize_finals=True)
        result = dict(index=i, row=history["row"], maximum=ceiling)
        if tier_envelope[i]["matching_layouts"]:
            result["capacity"] = [solve(history, seconds=2, use_counts=False,
                                        capacity_through=t)["status"] for t in (0, 1, 2, 3, 4)]
            variants = []
            events = history["events"]
            for _ in range(6):
                order = list(range(len(events)))
                # Apply independent adjacent swaps. Constant port and destination
                # tier histograms survive, even when op order changes.
                for j in range(len(events) - 1):
                    if rng.randrange(5) == 0:
                        order[j], order[j + 1] = order[j + 1], order[j]
                outcome = solve(dict(history, events=[events[j] for j in order]), seconds=3)
                variants.append(dict(order=order, **outcome))
            result["perturbations"] = variants
        print(i, ceiling["status"], len(ceiling.get("final_versions", [])),
              ceiling.get("maximum_bound"), result.get("capacity", []),
              dict(Counter(v["status"] for v in result.get("perturbations", []))), flush=True)
        output.append(result)
        (HERE / "sensitivity.json").write_text(json.dumps(output, indent=2) + "\n")

if __name__ == "__main__":
    main()
