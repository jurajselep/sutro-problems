"""Exact integer cut-position projection of the four-product prefix bound."""
from collections import Counter
import json

from frontier_join import ATTEMPTS


def main():
    archive = next(ATTEMPTS.glob("attempt_0323_*/work/traces448.json"))
    frontier = next(ATTEMPTS.glob("attempt_0237_*/work/frontier448.txt"))
    paths = json.loads(archive.read_text())["paths"]
    ids = [int(line.split()[0]) for line in frontier.read_text().splitlines()]
    counts = Counter()
    for row, trace in zip(ids, paths, strict=True):
        reads = [addr for _, _, src, *_ in trace["events"] for addr in src] + trace["exits"]
        budgets = {k: k + sum(a > k for a in reads) - 35 for k in range(1, max(reads) + 1)}
        paid = dict.fromkeys(budgets, 0)
        products = 0
        cuts = []
        for i, (op, _, src, *_) in enumerate(trace["events"]):
            # Above-tier ports at the head belong to the suffix.
            products += op == "mul"
            if all(paid[k] <= budget for k, budget in budgets.items()):
                cuts.append((i, products))
            for k in paid:
                paid[k] += sum(a > k for a in src)
        assert cuts
        status = "possible" if cuts[-1][1] >= 4 else "excluded"
        counts[status] += 1
        print(row, "last possible head", cuts[-1], status)
    print(counts)


if __name__ == "__main__":
    main()
