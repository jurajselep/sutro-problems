"""Canonical scoring and exact GF(2) replay with separate degree blocks."""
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
