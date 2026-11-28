"""Track one contracted output bit, with a first read of its source version."""
from collections import Counter
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
prior = next(WORK.parents[1].glob('attempt_0098_*/work'))
sys.path.insert(0, str(prior))
from dependency_paths import bits, build, insert, rank_mod
from rank_loss_cut import orthogonal, pair_contraction

def parity(x):
    return x.bit_count() & 1

def audit(path, discarded_mask=None):
    cost, states, args, kinds, _, quad, ends, linear = build(path, with_linear=True)
    suffix = {}
    for step in reversed(kinds):
        if kinds[step] != 'mul' or not quad[step]:
            continue
        old = suffix.copy()
        for source, _ in args[step]:
            insert(suffix, linear[source])
        if len(suffix) == 32:
            critical = step
            dual = orthogonal(old)
            break

    pivot = next(bits(dual))
    if pivot < 16:
        i, k = divmod(pivot, 4)
        selected = [(4*i + j, 16 + 4*k + j) for j in range(4)]
    else:
        k, j = divmod(pivot - 16, 4)
        selected = [(4*i + j, 4*i + k) for i in range(4)]

    def projected(value):
        contracted = pair_contraction(quad[value], dual)
        return sum(((contracted >> c) & 1) << j for j, (_, c) in enumerate(selected))

    seed = projected(critical)
    assert all(not projected(s) for s, op in kinds.items() if s > critical and op == 'mul')
    assert [projected(ends[o]) for o, _ in selected] == [1, 2, 4, 8]

    # Index each cut version by its first actual read, including exit.
    origin = states[critical - 1]
    first = {}
    for step, operands in args.items():
        if step >= critical:
            for slot, (v, a) in enumerate(operands):
                if origin.get(a) == v:
                    first.setdefault(a, (step, slot))
    homes = {value: addr for addr, value in states[-1].items()}
    for slot, v in enumerate(ends):
        a = homes[v]
        if origin.get(a) == v:
            first.setdefault(a, (len(kinds) + 1, slot))
    assert len(set(first.values())) == len(first)
    assert sum(a > 25 for a in first) >= 10

    carried = [(a, projected(origin[a]) << 32 | linear[origin[a]]) for a in first]
    assert rank_mod([seed << 32], [v for _, v in carried]) == 36 - bool(seed)
    charges = {}
    masks = range(1, 16) if discarded_mask is None else [discarded_mask]
    if discarded_mask is not None:
        assert parity(projected(1) & discarded_mask)
        assert 1 not in origin.values()
        if parity(seed & discarded_mask):
            assert all(not parity(projected(v) & discarded_mask) for v in origin.values())
    for mask in masks:
        # Change coordinates by replacing one of the four bits by the
        # selected scalar functional. The other three axes remain free.
        def selected_bit(value):
            return parity(mask & (value >> 32))

        if parity(seed & mask):
            branch = 'recomputation'
            # Discharge the chosen bit by the actual critical product. Cancel
            # it from each entering vector using the produced value.
            directions = [v ^ ((seed << 32) if selected_bit(v) else 0) for _, v in carried]
            assert rank_mod([], directions) == 35
            event = (critical, 'mul')
        else:
            branch = 'retention'
            a, witness = next((a, v) for a, v in carried if selected_bit(v))
            # Remove the charged cut version after eliminating its selected
            # bit from every other entering version.
            directions = [v ^ (witness if selected_bit(v) else 0)
                          for b, v in carried if b != a]
            assert rank_mod([seed << 32], directions) == 35 - bool(seed)
            event = (first[a], a)
        charges.setdefault(branch, (mask, event))
    print(path.name, f'cost={cost} cut={critical-1} seed={seed:04b}',
          f'live={len(first)} R25_crossings={sum(a > 25 for a in first)}', charges)
    return charges

def rows():
    rows = [tuple(map(int, line.split())) for line in (WORK/'minimum.rows').read_text().splitlines()]
    assert len(rows) == len(set(rows)) == 41
    for branch, required in [('retention', 34+1-25), ('recomputation', 35-25)]:
        survivors = [row for row in rows if row[12] >= required]
        counts = Counter(row[12] for row in rows)
        print(f'{branch}: R25 >= {required}; {len(survivors)}/{len(rows)} survive; histogram={dict(counts)}')
        assert not survivors

if __name__ == '__main__':
    rows()
    branches = set()
    for arg in sys.argv[1:]:
        branches.update(audit(Path(arg)))
    if sys.argv[1:]:
        assert branches == {'retention', 'recomputation'}
        source = Path(sys.argv[1]).read_text().splitlines()
        assert source[1] == 'mul 40,1,3' and source[4] == 'mul 16,1,4'
        for name, mask, operand in [('retention', 1, 3), ('recomputation', 2, 4)]:
            path = WORK / f'discarded_{name}.ir'
            inserted = [f'mul 60,1,{operand}', 'copy 60,3']
            path.write_text('\n'.join([source[0], *inserted, *source[1:]]) + '\n')
            assert set(audit(path, mask)) == {name}
