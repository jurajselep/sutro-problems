"""Read-cost breakdown for complete physical IR files."""
from collections import Counter
from pathlib import Path
import sys

from output_shear import ea


def read_cost(path):
    _, ops, outputs = ea.mm._parse(path.read_text())
    counts = Counter()
    for code, operands in ops:
        reads = operands[1:] if code == "copy" or len(operands) == 3 else operands
        counts[code] += sum(map(ea.addr_cost, reads))
    counts["exit"] = sum(map(ea.addr_cost, outputs))
    return sum(counts.values()), dict(sorted(counts.items()))


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        path = Path(arg)
        score, costs = read_cost(path)
        assert score == ea.verify_and_score_ir(path.read_text())
        print(path, score, costs)
