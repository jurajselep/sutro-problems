"""Track output-demanded reads of exact values, with read-before-write order."""
import argparse
import json
from collections import defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from matmul import matmul as mm


def key(poly):
    return tuple(sorted((monomial, coefficient) for monomial, coefficient in poly.items()
                        if coefficient))


def linear_bits(poly):
    return sum(1 << monomial[0] for monomial, coefficient in poly
               if len(monomial) == 1 and coefficient & 1)


def rank(vectors):
    basis = {}
    for vector in vectors:
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = vector
                break
            vector ^= basis[pivot]
    return len(basis)


def recovery(steps, polys, memory, cut, end, targets, cap):
    """Back-substitute each target's exact GF(2) linear coefficients."""
    support = set()
    recovered = []
    window = steps[cut:end]
    for target in targets:
        addresses = {target}
        for _, op, dst, _, sources in reversed(window):
            if dst in addresses:
                addresses.remove(dst)
                if op != 'mul':
                    # Symmetric difference cancels repeats, including add a,a.
                    for address, _ in sources:
                        addresses.symmetric_difference_update((address,))
        support.update(addresses)
        vector = 0
        for address in addresses:
            vector ^= linear_bits(polys[memory[address]])
        recovered.append(vector)
    final = memory.copy()
    for t, _, dst, _, _ in window:
        final[dst] = 31+t
    assert recovered == [linear_bits(polys[final[a]]) for a in targets]
    cone = set(targets)
    cone_high_ports = []
    for t, op, dst, _, sources in reversed(window):
        if dst in cone:
            cone.remove(dst)
            if op != 'mul':
                cone.update(a for a, _ in sources)
                cone_high_ports.extend((t, a) for a, _ in sources if a > cap)
    assert support <= cone
    cheap = [linear_bits(polys[memory[a]]) for a in support if a <= cap]
    high = sorted(a for a in support if a > cap)
    deficit = rank(cheap + recovered) - rank(cheap)
    assert deficit <= len(high)
    expensive_nonmul = [(t, a) for t, op, _, _, sources in window if op != 'mul'
                        for a, _ in sources if a > cap]
    for a in high:
        first = next((t for t, op, dst, _, sources in window
                      if (op != 'mul' and any(b == a for b, _ in sources))
                      or dst == a), None)
        assert first is not None and (first, a) in expensive_nonmul
    return dict(cut=cut, end=end, targets=targets, cheap_support=sorted(support-set(high)),
                high_support=high, rank_deficit=deficit, expensive_nonmul=expensive_nonmul,
                cone_high_ports=sorted(cone_high_ports))


def trace(path, cap):
    ir = path.read_text()
    inputs, ops, outputs = mm._parse(ir)
    mem = dict(zip(inputs, range(32)))
    polys = [key({(j,): 1}) for j in range(32)]
    steps = []
    for t, (op, operands) in enumerate(ops, 1):
        dst, *src = operands
        if op != 'copy' and len(src) == 1:
            src.insert(0, dst)
        ports = [(a, mem[a]) for a in src]
        args = [dict(polys[v]) for a, v in ports]
        p = args[0] if op == 'copy' else mm._POLYNOMIAL_BINARY[op](*args)
        steps.append((t, op, dst, mem.get(dst), ports))
        mem[dst] = len(polys)
        polys.append(key(p))
    demanded = defaultdict(list)
    for a in outputs:
        demanded[mem[a]].append((len(ops)+1, a))
    for t, _, dst, old, ports in reversed(steps):
        if demanded[31+t]:
            for a, v in ports:
                demanded[v].append((t,a))
    exact = defaultdict(list)
    for v, p in enumerate(polys):
        exact[p].extend((t, a, v) for t, a in demanded[v])
    high = [t for t, _, _, _, ports in steps for a, _ in ports if a > cap]
    high += [len(ops)+1 for a in outputs if a > cap]
    mem = dict(zip(inputs, range(32)))
    first = None
    for t, _, dst, old, ports in steps:
        mem[dst] = 31+t
        if dst > cap or old is None or not polys[old] or polys[31+t] == polys[old]:
            continue
        later = sorted(r for r in exact[polys[old]] if r[0] > t)
        if not demanded[old] or not later:
            continue
        first = dict(overwrite=t, address=dst, old_version=old,
                     last_old_read=max(demanded[old]), first_later=later[0],
                     last_later=later[-1],
                     surviving_exact=[a for a,v in mem.items() if polys[v] == polys[old]],
                     high_through_first_later=sum(t < h <= later[0][0] for h in high),
                     high_through_last_later=sum(t < h <= later[-1][0] for h in high))
        last_t, last_a, _ = later[-1]
        if last_a <= cap:
            first['last_use_cone'] = recovery(steps, polys, mem, t, last_t-1, [last_a], cap)
        break
    joint = None
    if path.name == 'two_spills.ir':
        cut_memory = dict(zip(inputs, range(32)))
        for t, _, dst, _, _ in steps[:4]:
            cut_memory[dst] = 31+t
        joint = recovery(steps, polys, cut_memory, 4, 8, [1, 3], cap)
        assert joint['rank_deficit'] == 2 and joint['high_support'] == [44, 45]
    pure_suffix = []
    pivot = None
    for t, _, _, _, ports in reversed(steps):
        pure_suffix.extend(linear_bits(polys[v]) for _, v in ports
                           if not any(len(m) == 2 and m[0] != m[1] and c & 1
                                      for m, c in polys[v]))
        if rank(pure_suffix) == 32:
            pivot = t
            break
    assert pivot is not None
    return dict(joint=joint, pivot=pivot, file=str(path), cap=cap, score=mm.score_4x4(ir), total_high=len(high), first=first)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('files', nargs='+', type=Path)
    p.add_argument('--caps', nargs='+', type=int, default=[4,9,16,25])
    args = p.parse_args()
    for file in args.files:
        for cap in args.caps:
            print(json.dumps(trace(file, cap)))
