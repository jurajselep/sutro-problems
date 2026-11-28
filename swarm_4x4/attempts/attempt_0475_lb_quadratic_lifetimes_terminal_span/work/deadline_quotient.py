"""Disjoint-window GF(2) quadratic read bounds from permanent output writes."""
import argparse
import json
from pathlib import Path

from matmul import score_4x4
from matmul.matmul import _parse


def add(basis, value):
    while value:
        pivot = value.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = value
            return
        value ^= basis[pivot]


LINEAR = (1 << 32) - 1


def product(a, b):
    if not a or not b:
        return 0
    assert (a | b) <= LINEAR
    result = 0
    while a:
        abit = a & -a
        a ^= abit
        i = abit.bit_length() - 1
        pending = b
        while pending:
            bbit = pending & -pending
            pending ^= bbit
            j = bbit.bit_length() - 1
            result ^= 1 << (32 + 32 * min(i, j) + max(i, j))
    return result


def replay(path):
    ir = path.read_text()
    score = score_4x4(ir)
    inputs, instructions, outputs = _parse(ir)
    mem = {addr: 1 << i for i, addr in enumerate(inputs)}
    states, ops, last = [mem.copy()], [], {}
    for op, (dst, *src) in instructions:
        if op != 'copy' and len(src) == 1:
            src.insert(0, dst)
        a, *tail = (mem[x] for x in src)
        val = (product(a, tail[0]) if op == 'mul' else
               a if op == 'copy' else a ^ tail[0])
        ops.append((op, dst, src))
        last[dst] = len(ops)
        mem[dst] = val
        states.append(mem.copy())
    deadlines = {last[a]: (a, mem[a] >> 32) for a in outputs}
    return score, states, ops, deadlines


def measure(states, ops, deadlines, tier, all_products):
    n = len(ops)
    best = [0] * (n + 1)
    predecessor = [None] * (n + 1)
    observed = [0]
    for ix, (_, _, src) in enumerate(ops):
        observed.append(observed[-1] +
                        sum(a > tier and states[ix][a] > LINEAR for a in src))
    biggest = (0, 0, 0)
    whole = 0
    # At boundaries without a deadline the same demand can only get weaker.
    ends = sorted(t for t, (addr, _) in deadlines.items() if addr <= tier)
    free_products = [(t, states[t][dst] >> 32)
                     for t, (op, dst, _) in enumerate(ops, 1)
                     if op == 'mul' and (all_products or dst <= tier)]
    for start in range(n):
        if best[start] > best[start + 1]:
            best[start + 1] = best[start]
            predecessor[start + 1] = (start, 0)
        base = {}
        for addr, value in states[start].items():
            if addr <= tier:
                add(base, value >> 32)
        wanted = []
        fresh_index = 0
        while fresh_index < len(free_products) and free_products[fresh_index][0] <= start:
            fresh_index += 1
        for end in ends:
            if end <= start:
                continue
            while fresh_index < len(free_products) and free_products[fresh_index][0] <= end:
                add(base, free_products[fresh_index][1])
                fresh_index += 1
            wanted.append(deadlines[end][1])
            with_targets = base.copy()
            for target in wanted:
                add(with_targets, target)
            floor = len(with_targets) - len(base)
            assert floor <= observed[end] - observed[start], (start, end, tier)
            if floor > biggest[0]:
                biggest = (floor, start, end)
            if best[start] + floor > best[end]:
                best[end] = best[start] + floor
                predecessor[end] = (start, floor)
        if start == 0 and ends:
            whole = floor

    windows = []
    at = n
    while at:
        if predecessor[at] is None:
            break
        start, floor = predecessor[at]
        if floor:
            windows.append((start, at, floor))
        at = start
    return dict(single=biggest, disjoint=best[n], initial=whole,
                windows=windows[::-1], observed=observed[-1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('files', type=Path, nargs='+')
    args = parser.parse_args()
    for path in args.files:
        score, states, ops, deadlines = replay(path)
        data = {tier: {'all': measure(states, ops, deadlines, tier, True),
                       'cheap': measure(states, ops, deadlines, tier, False)}
                for tier in (1, 4, 9, 16, 25)}
        print(json.dumps(dict(path=str(path), score=score, tiers=data)), flush=True)


if __name__ == '__main__':
    main()
