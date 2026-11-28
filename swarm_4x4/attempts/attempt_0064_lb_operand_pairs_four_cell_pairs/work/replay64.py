"""Replay both exact operands and distinguish eviction from a surviving cheap replica."""
from collections import Counter
import csv
from pathlib import Path
import sys

attempts = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(next(attempts.glob("attempt_0043_*/work"))))
from product_transitions import live_products, trace


def replay(program):
    steps, outputs = trace(program)
    exact = live_products(steps, outputs)
    initial = tuple(steps[0].cheap)
    covered = set(initial)
    most_recent = {}
    previous_pair = set()
    stats = Counter()
    writer = csv.writer(sys.stdout)
    writer.writerow(("instruction", "side", "address", "direction",
                     "previous_product_operand", "cheap_replica", "last_eviction", "repeated_charge"))

    for i, step in enumerate(steps):
        cheap_after = steps[i + 1].cheap if i + 1 < len(steps) else set()
        if i in exact:
            pair = set()
            for side, (address, (direction, quadratic)) in enumerate(zip(step.src, step.operands), 1):
                assert direction and not quadratic
                pair.add(direction)
                repeated = address > 4 and direction in covered
                writer.writerow((i + 1, side, address, hex(direction), direction in previous_pair,
                                 direction in step.cheap, most_recent.get(direction, ""), repeated))
                stats["operands"] += 1
                if address > 4:
                    stats["above_four"] += 1
                    stats["repeated_product_charge"] += repeated
                    stats["repeated_after_eviction"] += (
                        repeated and direction not in step.cheap and direction in most_recent
                    )
                    stats["previous_product_repeat_after_eviction"] += (
                        repeated and direction in previous_pair and direction not in step.cheap
                        and direction in most_recent
                    )
                    covered.add(direction)
            previous_pair = pair

        if 0 < step.dst <= 4:
            arriving = None
            if step.op == "copy" and step.src[0] > 4 and not step.quadratic:
                arriving = step.operands[0][0]
            elif step.op in {"add", "sub"} and not step.quadratic:
                arriving = step.operands[0][0] ^ step.operands[1][0]
            if arriving:
                stats["repeated_arrival_charge"] += arriving in covered
                covered.add(arriving)
        for direction in step.cheap - cheap_after:
            most_recent[direction] = i + 1
    print(dict(stats), file=sys.stderr)


if __name__ == "__main__":
    replay(Path(sys.argv[1]))
