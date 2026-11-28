"""Bit-packed GF(2) linear and alternating-quadratic replay for matmul v0 IR."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from matmul import score_4x4
from matmul.matmul import _parse


def bits(value):
    while value:
        bit = value & -value
        yield bit.bit_length() - 1
        value ^= bit


def insert(basis, vector):
    while vector:
        pivot = vector.bit_length()
        if pivot not in basis:
            basis[pivot] = vector
            return 1
        vector ^= basis[pivot]
    return 0


def rank_mod(generators, vectors):
    basis = {}
    for value in generators:
        insert(basis, value)
    return sum(insert(basis, value) for value in vectors)


def build(path, *, with_linear):
    ir = path.read_text()
    cost = score_4x4(ir)
    inputs, ops, outputs = _parse(ir)
    memory = {a: -i for i, a in enumerate(inputs, 1)}
    linear = {-i: 1 << (i - 1) for i in range(1, len(inputs) + 1)}
    quad = dict.fromkeys(linear, 0)
    states = [memory.copy()]
    args, kinds, dsts = {}, {}, {}
    for t, (op, (dst, *srcs)) in enumerate(ops, 1):
        if op != 'copy' and len(srcs) == 1:
            srcs.insert(0, dst)
        operands = [memory[a] for a in srcs]
        args[t] = list(zip(operands, srcs))
        kinds[t], dsts[t] = op, dst
        if op == 'copy':
            u, = operands
            linear[t], quad[t] = linear[u], quad[u]
        else:
            u, v = operands
            if op == 'mul':
                linear[t], quad[t] = 0, 0
                # If one factor has a visible quadratic term, the checked
                # degree bound implies the other factor is identically zero.
                if not quad[u] and not quad[v]:
                    for i in bits(linear[u]):
                        for j in bits(linear[v]):
                            if i != j:
                                quad[t] ^= 1 << (32 * min(i, j) + max(i, j))
            else:
                linear[t], quad[t] = linear[u] ^ linear[v], quad[u] ^ quad[v]
        memory[dst] = t
        states.append(memory.copy())
    values = cost, states, args, kinds, dsts, quad, [memory[a] for a in outputs]
    return (*values, linear) if with_linear else values
