"""Emit coordinate-separator fixtures for the three incumbent R25 windows."""
from pathlib import Path

from deadline_quotient import add, replay


def reduce(basis, v):
    for k in sorted(basis, reverse=True):
        if v >> k & 1:
            v ^= basis[k]
    return v


def separators(base, target):
    independent = []
    growing = base.copy()
    for addr, q in target:
        if reduce(growing, q):
            add(growing, q)
            independent.append((addr, q))
    # Echelon rows carry the desired evaluation on each chosen output.
    with_tags = {}
    for q, mask in ([(q, 0) for q in base.values()] +
                    [(q, 1 << i) for i, (_, q) in enumerate(independent)]):
        while q:
            pivot = q.bit_length() - 1
            if pivot not in with_tags:
                with_tags[pivot] = q, mask
                break
            row, tag = with_tags[pivot]
            q ^= row
            mask ^= tag
        assert q or not mask
    # Non-pivot coordinates receive coefficient zero.
    supports = [0] * len(independent)
    for pivot, (row, mask) in sorted(with_tags.items()):
        for i, support in enumerate(supports):
            if ((mask >> i) ^ (row & support).bit_count()) & 1:
                supports[i] |= 1 << pivot
    for i, support in enumerate(supports):
        assert all((q & support).bit_count() % 2 == 0 for q in base.values())
        assert all((q & support).bit_count() % 2 == (i == j)
                   for j, (_, q) in enumerate(independent))
    rows = [[divmod(k, 32) for k in range(support.bit_length()) if support >> k & 1]
            for support in supports]
    return [addr for addr, _ in independent], rows


def main():
    path = Path("candidate/best_4x4.ir")
    _, states, ops, deadlines = replay(path)
    outs = sorted(a for a, _ in deadlines.values())
    windows = [(0, 111), (111, 115), (115, 137)]
    inputs = path.read_text().splitlines()[0].split(',')
    f = Path('work/WitnessData.lean')
    pairs = []
    for start, end in windows:
        live = set(outs)
        for _, dst, src in reversed(ops[end:]):
            live.discard(dst)
            live.update(src)
        base = {}
        for a, v in states[start].items():
            if a <= 25:
                add(base, v >> 32)
        for a in live:
            if a > 25:
                add(base, states[end][a] >> 32)
        for ix in range(start, len(ops)):
            op, dst, _ = ops[ix]
            if op == 'mul' and (ix >= end or dst <= 25):
                add(base, states[ix+1][dst] >> 32)
        pairs.append(separators(base, sorted(deadlines.values())))
    out = ['import Matmul4x4.Proofs.DeadlineQuotient',
           'open Matmul4x4.Spec Matmul4x4.Proofs.Algebra',
           'namespace QuotientWitness',
           'def inputs : List Nat := [' + ', '.join(inputs) + ']',
           f'def outputs : List Nat := {outs}']
    for i, ((start, end), (addrs, rows)) in enumerate(zip(windows, pairs)):
        assert all(len(row) == 1 for row in rows)
        terms = [f'.{op} {dst} ' + ' '.join(map(str, src)) for op, dst, src in ops[start:end]]
        out += [f'def w{i} : List Inst := [\n  ' + ',\n  '.join(terms) + '\n]',
                f'def a{i} : List Nat := {addrs}',
                f'def r{i} : List (Fin 32 × Fin 32) := {[row[0] for row in rows]}']
        print(start, end, addrs, rows)
    out += ['end QuotientWitness', '']
    f.write_text('\n'.join(out))


if __name__ == '__main__':
    main()
