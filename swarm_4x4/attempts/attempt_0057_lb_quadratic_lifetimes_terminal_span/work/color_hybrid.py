"""Exactly color the high values while preserving all address-1..4 accesses."""
from collections import Counter
from dataclasses import dataclass
from math import isqrt
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix

from hybrid_terminal import inspect, mm


@dataclass
class Value:
    address: int
    birth: int
    last_use: int = 0
    uses: int = 0


def color(ir, carry_tier=None):
    inputs, ops, outputs = mm._parse(ir)
    values = []
    memory = {}

    def write(address, birth):
        idx = len(values)
        values.append(Value(address, birth))
        memory[address] = idx
        return idx

    def read(address, time):
        idx = memory[address]
        values[idx].last_use = time
        values[idx].uses += 1
        return idx

    input_ids = [write(a, 0) for a in inputs]
    operations = []
    for time, (op, (dst, *srcs)) in enumerate(ops, 1):
        source_ids = [read(a, time) for a in srcs]
        operations.append((op, write(dst, time), source_ids))
    output_ids = [read(a, len(ops) + 1) for a in outputs]
    high = sorted([i for i, v in enumerate(values) if v.address > 4],
                  key=lambda i: values[i].birth)
    assert all(values[i].uses for i in high)
    # With one address per high value, any coloring can be compressed into
    # the first len(high) high addresses without increasing a read cost.
    tiers = list(range(3, isqrt(4 + len(high) - 1) + 2))
    row_count = len(high) + len(tiers) * (len(ops) + 1)
    matrix = lil_matrix((row_count, len(high) * len(tiers)))
    lb = np.full(row_count, -np.inf)
    ub = np.ones(row_count)
    lb[:len(high)] = 1
    costs = []
    for j, t in enumerate(tiers):
        base = len(high) + j * (len(ops) + 1)
        ub[base:base + len(ops) + 1] = 2 * t - 1
    for i, idx in enumerate(high):
        value = values[idx]
        for j, t in enumerate(tiers):
            column = i * len(tiers) + j
            matrix[i, column] = 1
            base = len(high) + j * (len(ops) + 1)
            matrix[base + value.birth:base + value.last_use, column] = 1
            costs.append(t * value.uses)
    upper = np.ones(len(costs))
    if carry_tier is not None:
        index = next(i for i, idx in enumerate(high) if values[idx].address == 53)
        for j, t in enumerate(tiers):
            upper[index * len(tiers) + j] = int(t == carry_tier)
    result = milp(costs, integrality=np.ones(len(costs)), bounds=Bounds(0, upper),
                  constraints=LinearConstraint(matrix.tocsr(), lb, ub),
                  options={"mip_rel_gap": 0})
    assert result.status == 0 and result.mip_gap == 0, result.message
    chosen = np.argmax(result.x.reshape(len(high), len(tiers)), axis=1)
    allocation = {i: v.address for i, v in enumerate(values) if v.address <= 4}
    ending = {a: 0 for t in tiers for a in range((t - 1) ** 2 + 1, t ** 2 + 1)}
    for idx, j in zip(high, chosen):
        t = tiers[j]
        value = values[idx]
        address = next(a for a in range((t - 1) ** 2 + 1, t ** 2 + 1)
                       if ending[a] <= value.birth)
        ending[address] = value.last_use
        allocation[idx] = address

    def fields(indices):
        return ",".join(str(allocation[i]) for i in indices)

    lines = [fields(input_ids)]
    lines.extend(f"{op} {fields([dst, *srcs])}" for op, dst, srcs in operations)
    lines.append(fields(output_ids))
    colored = "\n".join(lines) + "\n"
    cheap_cost = sum(isqrt(v.address - 1) + 1 for v in values if v.address <= 4
                     for _ in range(v.uses))
    original = inspect(ir)
    verified = inspect(colored)
    assert verified[0] == round(result.fun) + cheap_cost
    assert (original[1], len(original[2]), original[3:]) == (
        verified[1], len(verified[2]), verified[3:])
    return colored, verified, Counter(tiers[j] for j in chosen)


source = Path(__file__).with_name("hybrid_terminal.ir")
colored, verified, tiers = color(source.read_text())
source.with_name("hybrid_terminal_colored.ir").write_text(colored)
print(verified, "high values by tier", dict(sorted(tiers.items())))
colored, verified, tiers = color(source.read_text(), carry_tier=3)
source.with_name("hybrid_terminal_tier3.ir").write_text(colored)
print(verified, "high values by tier", dict(sorted(tiers.items())))
