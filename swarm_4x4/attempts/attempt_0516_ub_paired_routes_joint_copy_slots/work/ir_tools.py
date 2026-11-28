"""Exact time-indexed copy routing on a fixed arithmetic trace."""
import argparse
from bisect import bisect_right
import json
from collections import Counter, defaultdict
from math import isqrt
from pathlib import Path

from ortools.sat.python import cp_model


def parse(path):
    lines = Path(path).read_text().splitlines()
    inputs = [int(x) for x in lines[0].split(',')]
    mem = dict(zip(inputs, range(len(inputs))))
    address = list(inputs)
    root = list(range(len(inputs)))
    events = {}
    arithmetic = 0
    slot = 0
    for line in lines[1:-1]:
        op, args = line.split()
        dst, *src = map(int, args.split(','))
        if op != 'copy' and len(src) == 1:
            src.insert(0, dst)
        operands = [mem[a] for a in src]
        if op == 'copy':
            slot += 1
            tick = 16 * arithmetic + 2 * slot
            semantic = root[operands[0]]
        else:
            semantic = len(inputs) + arithmetic
            arithmetic += 1
            tick = 16 * arithmetic
            slot = 0
        mem[dst] = len(root)
        events[tick] = (op, len(root), operands)
        root.append(semantic)
        address.append(dst)
    exit_tick = 16 * (arithmetic + 1)
    events[exit_tick] = ('exit', None, [mem[int(a)] for a in lines[-1].split(',')])
    return events, root, [1 + isqrt(a - 1) for a in address], exit_tick


def color(events, tiers):
    """Drop operands after their last read and reuse freed slots for writes."""
    last = {}
    for tick, (_, _, operands) in events.items():
        for replica in operands:
            last[replica] = tick
    free = {t: set(range((t - 1)**2 + 1, t**2 + 1)) for t in range(1, 8)}
    addr = {}

    def allocate(replica):
        choices = free[tiers[replica]]
        addr[replica] = min(choices)
        choices.remove(addr[replica])

    for i in range(32):
        allocate(i)
    lines = [','.join(str(addr[i]) for i in range(32))]
    for tick, (op, dest, operands) in sorted(events.items()):
        reads = [addr[i] for i in operands]
        if op == 'exit':
            lines.append(','.join(map(str, reads)))
            break
        for i in set(operands):
            if last[i] == tick:
                free[tiers[i]].add(addr[i])
        allocate(dest)
        lines.append(f"{op} {','.join(map(str, [addr[dest], *reads]))}")
        if dest not in last:
            free[tiers[dest]].add(addr[dest])
    return '\n'.join(lines) + '\n'


def signature(events, root):
    return [(op, tuple(root[i] for i in operands))
            for op, _, operands in events.values() if op != 'copy']


