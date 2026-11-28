"""Replay linear forms modulo 2 and check quotient costs at each product group."""
from pathlib import Path
import re
import csv

def rank(vectors):
    pivots = {}
    for value in vectors:
        while value:
            bit = value.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = value
                break
            value ^= pivots[bit]
    return len(pivots)

def linear_trace(path):
    lines = path.read_text().splitlines()
    inputs = list(map(int, lines[0].split(',')))
    memory = {addr: 1 << i for i, addr in enumerate(inputs)}
    for pc, line in enumerate(lines[1:], 1):
        match = re.fullmatch(r'(add|sub|copy|mul) (\d+(?:,\d+)*)', line)
        if not match:
            assert pc == len(lines)-1, line
            break
        op, operands = match.groups()
        dst, *srcs = map(int, operands.split(','))
        yield pc, op, dst, srcs, memory.copy()
        values = [memory[s] for s in srcs]
        memory[dst] = 0 if op == 'mul' else values[0] ^ (values[1] if len(values) == 2 else 0)

def probe(trace, width):
    begin = 0
    results = []
    while begin < len(trace):
        end = begin
        indices = 0
        while end < len(trace) and indices < width:
            indices += trace[end][1] == 'mul'
            end += 1
        if not indices:
            break
        resident = [trace[begin][4].get(a, 0) for a in range(1, 5)]
        operands = []
        scratch_operands = []
        direct = writes = reads = 0
        for _, op, dst, srcs, memory in trace[begin:end]:
            high = sum(a > 4 for a in srcs)
            if op == 'mul':
                operands.extend(memory[a] for a in srcs)
                scratch_operands.extend(memory[a] for a in srcs if a <= 4)
                direct += high
                reads += high
            elif dst <= 4 and high:
                writes += 1
                reads += high
        demand = rank(resident + operands) - rank(resident)
        scratch_demand = rank(resident + scratch_operands) - rank(resident)
        assert scratch_demand <= writes
        assert demand <= writes + direct <= reads
        results.append((trace[begin][0], trace[end-1][0], demand, scratch_demand, writes, direct, reads))
        begin = end
    return results

def main():
    # Two external sources in one write supply just the sum's direction.
    initial = {addr: 1 << (addr-1) for addr in range(1, 7)}
    updated = {**initial, 1: initial[5] ^ initial[6]}
    example = [(1, 'add', 1, [5, 6], initial), (2, 'mul', 7, [1, 2], updated)]
    assert probe(example, 1) == [(1, 2, 1, 1, 1, 0, 2)]
    trace = list(linear_trace(Path('candidate/best_4x4.ir')))
    with Path('work/trace_rank.csv').open('w') as f:
        out = csv.writer(f)
        out.writerow(['group_width','start','end','rank','cheap_operand_rank','writes','direct','read_slots'])
        for width in (1, 2, 4, 8, 64):
            results = probe(trace, width)
            out.writerows((width, *r) for r in results)
            print(f'width={width}, groups={len(results)}, projected rank={sum(r[2] for r in results)}, '
                  f'cheap operand rank={sum(r[3] for r in results)}, '
                  f'arrival slots={sum(r[4]+r[5] for r in results)}, '
                  f'read slots={sum(r[6] for r in results)}')

if __name__ == '__main__':
    main()
