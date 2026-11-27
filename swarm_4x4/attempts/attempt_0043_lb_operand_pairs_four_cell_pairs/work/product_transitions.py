"""Track both exact-product operands and their cheap residency on an IR trace."""
import argparse
import csv
from dataclasses import dataclass
from pathlib import Path
import sys


@dataclass(frozen=True)
class Step:
    op: str
    dst: int
    src: tuple[int, ...]
    operands: tuple[tuple[int, int], ...]
    quadratic: int
    cheap: frozenset[int]


def wedge(left, right):
    value = 0
    for i in range(32):
        for j in range(i + 1, 32):
            bit = (((left >> i) & (right >> j)) ^ ((right >> i) & (left >> j))) & 1
            value |= bit << (32 * i + j)
    return value


def trace(path):
    inputs, *instructions, outputs = path.read_text().splitlines()
    mem = {int(addr): (1 << i, 0) for i, addr in enumerate(inputs.split(","))}
    steps = []
    for line in instructions:
        op, args = line.split()
        dst, *src = map(int, args.split(","))
        operands = tuple(mem[a] for a in src)
        cheap = frozenset(
            linear for a, (linear, quadratic) in mem.items()
            if 1 <= a <= 4 and linear and quadratic == 0
        )
        if op == "copy":
            result = operands[0]
        else:
            (left, qleft), (right, qright) = operands
            if op == "mul":
                assert qleft == qright == 0
                result = (0, wedge(left, right))
            else:
                assert op in {"add", "sub"}
                result = (left ^ right, qleft ^ qright)
        mem[dst] = result
        steps.append(Step(op, dst, tuple(src), operands, result[1], cheap))
    return steps, set(map(int, outputs.split(",")))


def live_products(steps, live):
    exact = set()
    for i, step in reversed(list(enumerate(steps))):
        if step.dst not in live:
            continue
        live.remove(step.dst)
        if not step.quadratic:
            continue
        if step.op == "mul":
            exact.add(i)
        else:
            live.update(a for a, (_, q) in zip(step.src, step.operands) if q)
    return exact


def transitions(steps, exact):
    ever_cheap = set()
    previous_directions = set()
    previous_cheap = set()
    for i, step in enumerate(steps):
        ever_cheap.update(step.cheap)
        if i not in exact:
            continue
        current_directions = {linear for linear, _ in step.operands}
        for a, (linear, _) in zip(step.src, step.operands):
            if a <= 4:
                status = "cheap"
            elif linear in step.cheap:
                status = "expensive_with_cheap_replica"
            elif linear in ever_cheap:
                status = "expensive_after_cheap_eviction"
            else:
                status = "expensive_never_cheap"
            yield (
                i + 1, a, hex(linear), int(linear in previous_directions),
                int(linear in previous_cheap), status,
            )
        previous_directions = current_directions
        previous_cheap = step.cheap


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("program", type=Path)
    args = parser.parse_args()
    steps, outputs = trace(args.program)
    writer = csv.writer(sys.stdout)
    writer.writerow(["instruction", "source", "direction", "previous_operand",
                     "cheap_at_previous_product", "read"])
    writer.writerows(transitions(steps, live_products(steps, outputs)))


if __name__ == "__main__":
    main()
