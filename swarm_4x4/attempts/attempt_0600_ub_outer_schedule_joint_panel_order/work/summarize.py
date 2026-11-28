"""Check that each reported family floor is attained by a scored witness."""
import argparse
import json

from cyclic import WORK, ea


def summarize(name):
    records = [
        json.loads(line)
        for line in (WORK / (name + ".log")).read_text().splitlines()
        if line.startswith("{")
    ]
    best = json.loads((WORK / (name + "-best.json")).read_text())
    witness = ea.verify_and_score_ir((WORK / (name + "-best.ir")).read_text())
    floors = [r["floor"] for r in records]
    assert min(floors) == witness == best["cost"]
    assert best["exact"]
    print(name, "n", len(records), "floor range", (min(floors), max(floors)),
          "timed allocations", sum(r.get("exact") is False for r in records),
          "exact checks", sum(r.get("exact") is True for r in records),
          "minimum", witness, "case", best["case"], flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("names", nargs="+")
    for name in parser.parse_args().names:
        summarize(name)
