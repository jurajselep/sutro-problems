"""Report exact concrete read costs and instruction counts for emitted programs."""
from collections import Counter
from math import isqrt
from pathlib import Path
import sys


def read_costs(path):
    _, *instructions, outputs = Path(path).read_text().splitlines()
    counts = Counter()
    costs = Counter()
    for line in instructions:
        operation, operands = line.split()
        counts[operation] += 1
        addresses = operands.split(",")
        sources = addresses if operation != "copy" and len(addresses) == 2 else addresses[1:]
        costs[operation] += sum(1 + isqrt(int(addr) - 1) for addr in sources)
    costs["exit"] = sum(1 + isqrt(int(addr) - 1) for addr in outputs.split(","))
    return costs, counts


if __name__ == "__main__":
    for path in sys.argv[1:]:
        costs, counts = read_costs(path)
        print(path, "total", sum(costs.values()), "read_costs", dict(costs), "instructions", dict(counts))
