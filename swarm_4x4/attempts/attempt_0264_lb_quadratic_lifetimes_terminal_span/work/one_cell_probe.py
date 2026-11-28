"""One-free-cheap-cell residual ranks after the penultimate cheap output."""
import argparse
from itertools import combinations
from pathlib import Path
from collections import Counter

from rank_components import build, form_rank, reduction


def output_projection(i, j):
    variables = sorted([4*i+k for k in range(4)] + [16+4*k+j for k in range(4)])
    return sum(1 << (32*u+v) for u, v in combinations(variables, 2))


def probe(path, tier=4):
    cost, states, args, kinds, dsts, quad, ends = build(path)
    cheap_ends = sorted(t for t in ends if dsts[t] <= tier)
    if len(cheap_ends) != tier:
        print(path.name, cost, 'only', len(cheap_ends), 'cheap outputs')
        return
    cut = cheap_ends[-2]
    info = []
    for i, term in enumerate(ends):
        if term <= cut:
            continue
        mask = output_projection(*divmod(i,4))
        roots = {v: quad[v] & mask for v in states[cut].values() if quad[v] & mask}
        capacity = {v: form_rank(q) for v, q in roots.items()}
        capacity.update({t: 2 for t in range(cut+1, term)
                         if kinds[t] == 'mul' and quad[t] & mask})
        # Select the largest available root ranks, independently of tier.
        rank = form_rank(quad[term] & mask)
        room, n = 0, 0
        for r in sorted(capacity.values(), reverse=True):
            room += r
            n += 1
            if room >= rank:
                break
        assert room >= rank
        # Strengthen rank packing with the actual restricted root forms.
        candidates = [quad[v] & mask for v in capacity]
        can_use_one = (quad[term] & mask) in candidates
        if not can_use_one:
            n = max(n, 2)
        root_high = {v for a,v in states[cut].items() if a > tier and v in capacity}
        root_high.update(v for v in capacity if v > cut and dsts[v] > tier)
        # A mandatory expensive root requires a read even when no merge occurs.
        high_roots = {v for v in root_high
                      if reduction(quad[w] & mask for w in capacity if w != v)(quad[term] & mask)}
        bound = max(n - 1, len(high_roots))

        # Independent backward replay certifies that the paid merge events
        # are distinct, in the window, and each has an expensive input.
        work = [term]
        seen = set()
        reached_roots = set()
        charged = set()
        while work:
            v = work.pop()
            if v in seen:
                continue
            seen.add(v)
            if v <= cut or kinds[v] == 'mul':
                reached_roots.add(v)
                continue
            operands = [(p, a) for p, a in args[v] if quad[p] & mask]
            assert len(operands) in (1, 2)
            if len(operands) == 2:
                high = [(v, k) for k, (_, a) in enumerate(operands) if a > tier]
                assert high
                charged.add(high[0])
            work.extend(p for p, _ in operands)
        assert n - 1 <= len(reached_roots) - 1 <= len(charged)
        assert high_roots <= reached_roots
        actual = sum(a > tier and bool(quad[p]) for t in range(cut+1,term+1)
                     for p,a in args[t])
        assert max(bound, len(charged)) <= actual
        info.append((i, sorted(Counter(capacity.values()).items()), bound, len(charged), actual))
    print(path.name, cost, 'cut', cut, 'targets (output, root rank counts, floor, charged, actual)', info)


def make_control(path, residual):
    assert residual in (2, 4, 6, 8)
    # Inputs are never overwritten. Three cheap outputs finalize in 4,3,2.
    inputs = list(range(10,42))
    outputs = list(range(50,62)) + [4,3,2,1]
    ops = []
    def product(i,j,k,d):
        ops.append(f'mul {d},{inputs[4*i+k]},{inputs[16+4*k+j]}')
    def make_output(o, size, destination):
        i,j = divmod(o,4)
        product(i,j,0,destination if size == 1 else 1)
        for k in range(1,size):
            product(i,j,k,2)
            d = destination if k == size-1 else 1
            ops.append(f'add {d},1,2')
    make_output(15,residual//2,49)
    for o in range(15):
        make_output(o,4,outputs[o])
    if residual < 8:
        first = residual // 2
        product(3,3,first,1)
        ops.append('add 1,49,1')
        for k in range(first + 1, 4):
            product(3,3,k,48)
            ops.append('add 1,1,48')
    else:
        ops.append('copy 1,49')
    path.write_text(','.join(map(str,inputs)) + '\n' + '\n'.join(ops) + '\n'
                    + ','.join(map(str,outputs)) + '\n')
    _, _, args, _, _, quad, _ = build(path)
    count = sum(a > 4 and bool(quad[v]) for sources in args.values() for v,a in sources)
    assert count == max(1, 4 - residual // 2)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('paths', nargs='*', type=Path)
    parser.add_argument('--control-dir', type=Path)
    args = parser.parse_args()
    if args.control_dir:
        for rank in (2, 4, 6, 8):
            file = args.control_dir / f'one_cheap_rank{rank}.ir'
            make_control(file, rank)
            args.paths.append(file)
    for path in args.paths:
        probe(path)
