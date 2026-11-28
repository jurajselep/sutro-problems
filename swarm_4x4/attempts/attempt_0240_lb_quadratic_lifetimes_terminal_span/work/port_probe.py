"""Track exact read-event bottlenecks for prefix information (GF(2))."""
import sys
from pathlib import Path
from collections import Counter
sys.dont_write_bytecode = True
work = Path(__file__).resolve().parent
swarm = work.parents[2]
sys.path.insert(0, str(next((swarm / 'attempts').glob('attempt_0098_*/work'))))
from dependency_paths import build, rank_mod


def critical_cut(states, args, quad, linear):
    for cut in range(len(states) - 1, -1, -1):
        reads = [linear[v] for j, parents in args.items() if j > cut
                 for v, _ in parents if not quad[v]]
        if rank_mod([], reads) == 32:
            return cut
    raise AssertionError('missing full span')


def transfer(path):
    cost, states, args, kinds, dest, quad, ends, linear = build(path, with_linear=True)
    cut = critical_cut(states, args, quad, linear)
    versions = sorted(states[cut].values())
    basis = {v: 1 << i for i, v in enumerate(versions)}
    shadows = {v: linear[v] | quad[v] << 32 for v in versions}
    tags = basis.copy()
    demand = []
    uses = []
    for j, operands in args.items():
        if j <= cut:
            continue
        use = 0
        for slot, (v, a) in enumerate(operands):
            if not quad[v]:
                demand.append(tags[v])
            if v in basis:
                uses.append((j, slot, a, v, not quad[v]))
            use ^= tags[v]
        tags[j] = 0 if kinds[j] == 'mul' else use
    final = len(args) + 1
    for slot, v in enumerate(ends):
        if v in basis:
            uses.append((final, slot, dest[v], v, True))
        demand.append(tags[v])

    def evaluate(mask):
        value = 0
        for v, bit in basis.items():
            if mask & bit:
                value ^= shadows[v]
        return value

    actual = [evaluate(row) for row in demand]
    dim = rank_mod([], actual)
    structural = rank_mod([], demand)
    assert 35 <= dim <= structural
    demand_mask = 0
    for row in demand:
        demand_mask |= row
    print(path.name, 'score', cost, 'cut', cut, 'joint rank/transfer rank', dim, structural)
    for tier in (4, 9, 16, 25):
        paid = [(j,s,a,v,pure) for j,s,a,v,pure in uses if a > tier]
        counts = Counter(v for _,_,_,v,_ in paid)
        single_merges = [(j, v, w) for j, s, a, v, pure in paid
                          for k, t, b, w, other in paid
                          if j == k < final and s < t and v != w and
                          not pure and not other and counts[v] == counts[w] == 1]
        for j, v, w in single_merges:
            assert all(bool(row & basis[v]) == bool(row & basis[w]) for row in demand)
        active = {v for _,_,_,v,_ in paid if demand_mask & basis[v]}
        free = [shadows[v] for a,v in states[cut].items() if a <= tier]
        due = rank_mod(free, actual)
        assert due <= len(active)
        print(tier, 'quotient/active/all-cut-ports', due, len(active), len(counts),
              'single-use merges', len(single_merges),
              'R', sum(a > tier for ps in args.values() for _,a in ps) +
                   sum(dest[v] > tier for v in ends))


def rank_losses(path):
    _, states, args, kinds, dest, quad, ends, linear = build(path, with_linear=True)
    critical = critical_cut(states, args, quad, linear)
    all_events = [(j, v) for j, operands in args.items() for v, _ in operands]
    all_events.extend((len(args) + 1, v) for v in ends)
    last_read = {}
    for j, v in all_events:
        last_read[v] = j

    def useful(cut):
        return {v for v in states[cut].values() if last_read.get(v, 0) > cut}

    def dim_operands(cut):
        return rank_mod([], [linear[v] for j, operands in args.items()
                             if j > cut and kinds[j] == 'mul' and quad[j]
                             for v, _ in operands])

    post_rank = dim_operands(critical + 1)
    second = next((j for j in range(critical + 2, len(states))
                   if dim_operands(j) < post_rank), None)
    if second is None:
        print(path.name, 'no second loss')
        return
    widths = [len(useful(j)) for j in range(second)]
    critical_linear = rank_mod([], [linear[v] for v in useful(critical)])
    critical_joint = rank_mod([], [linear[v] | quad[v] << 32 for v in useful(critical)])
    def kernel_basis(cut):
        pivots = {}
        kernel = []
        for v in sorted(useful(cut)):
            l, q = linear[v], quad[v]
            while l:
                pivot = l.bit_length()
                if pivot not in pivots:
                    pivots[pivot] = l, q
                    break
                other_l, other_q = pivots[pivot]
                l ^= other_l
                q ^= other_q
            else:
                kernel.append(q)
        return kernel

    kernel = kernel_basis(critical)
    wedge_members = [j for j in range(1, critical + 1)
                     if kinds[j] == 'mul' and quad[j] and
                     rank_mod(kernel, [quad[j]]) == 0]
    assert rank_mod([], kernel) == critical_joint - critical_linear
    if dim_operands(critical) == 32 and max(widths[:critical + 1]) == 35:
        assert wedge_members
    carried = [j for j in range(critical + 2, second)
               if kinds[j] == 'mul' and j in useful(j)]
    print(path.name, 'heads', critical + 1, second,
          'operand ranks', (dim_operands(critical), post_rank, dim_operands(second)),
          'prefix max live', max(widths[:critical + 1]),
          'window max live', max(widths[critical + 1:]),
          'critical pure quadratic dimension', critical_joint - critical_linear,
          'intervening useful products', len(carried),
          'prefix wedges in this space', wedge_members)


if __name__ == '__main__':
    for file in sys.argv[1:]:
        transfer(Path(file))
        rank_losses(Path(file))
