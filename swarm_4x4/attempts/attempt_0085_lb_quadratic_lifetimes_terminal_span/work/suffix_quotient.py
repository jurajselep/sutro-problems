"""Exact F2 exterior-quadratic cut certificate and trace profiler."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

PAIRS = {pair: i for i, pair in enumerate(combinations(range(32), 2))}
TARGET = [
    sum(1 << PAIRS[4*i+k, 16+4*k+j] for k in range(4))
    for i in range(4) for j in range(4)
]


def insert(basis, vector):
    while vector:
        pivot = vector.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = vector
            return
        vector ^= basis[pivot]


def basis(vectors):
    result = {}
    for vector in vectors:
        insert(result, vector)
    return result


def wedge(left, right):
    return sum(
        (((left >> i & right >> j) ^ (left >> j & right >> i)) & 1) << p
        for (i, j), p in PAIRS.items()
    )


def operand_annihilator(linear_basis):
    coordinate_masks = [0] * 32
    pivots = sorted(linear_basis.items(), reverse=True)
    for i in range(32):
        reduced = 1 << i
        for pivot, vector in pivots:
            if reduced >> pivot & 1:
                reduced ^= vector
        while reduced:
            low = reduced & -reduced
            coordinate_masks[low.bit_length()-1] |= 1 << i
            reduced ^= low
    return [mask for mask in coordinate_masks if mask]


PAIR_LIST = tuple(PAIRS)


def hull_signature(form, annihilator):
    rows = [0] * 32
    while form:
        low = form & -form
        i, j = PAIR_LIST[low.bit_length()-1]
        rows[i] ^= 1 << j
        rows[j] ^= 1 << i
        form ^= low
    signature = 0
    for mask in annihilator:
        contraction = 0
        while mask:
            low = mask & -mask
            contraction ^= rows[low.bit_length()-1]
            mask ^= low
        signature = (signature << 32) | contraction
    return signature


def quotient_pivots(free_basis):
    """Construct characters that kill the free span and separate target classes."""
    tagged = {p: (row, 0) for p, row in free_basis.items()}

    def reduce(form):
        tag = 0
        for p, (row, label) in sorted(tagged.items(), reverse=True):
            if form >> p & 1:
                form ^= row
                tag ^= label
        return form, tag

    selected = []
    for target in TARGET:
        remainder, label = reduce(target)
        if remainder:
            j = len(selected)
            tagged[remainder.bit_length()-1] = (remainder, label ^ (1 << j))
            selected.append(target)
    assert all(reduce(q) == (0, 0) for q in free_basis.values())
    assert all(reduce(q) == (0, 1 << j) for j, q in enumerate(selected))
    return len(selected)


def audit(path):
    lines = Path(path).read_text().strip().splitlines()
    addresses = lambda s: list(map(int, s.split(',')))
    memory = {a: (1 << i, 0, -1) for i, a in enumerate(addresses(lines[0]))}
    products = []
    operands = []
    writes = {}
    reads = []
    for t, line in enumerate(lines[1:-1]):
        op, args = line.split()
        dst, *src = addresses(args)
        values = [memory[a] for a in src]
        reads.append(list(zip(src, values)))
        product, operand_pair = 0, ()
        if op == 'mul':
            assert all(q == 0 for _, q, _ in values)
            operand_pair = tuple(l for l, _, _ in values)
            product = wedge(*operand_pair)
            l, q = 0, product
        else:
            assert op in ('add', 'sub', 'copy')
            l, q = 0, 0
            for v, w, _ in values:
                l, q = l ^ v, q ^ w
        products.append(product)
        operands.append(operand_pair)
        memory[dst] = (l, q, t)
        writes[t] = dst
    exits = addresses(lines[-1])
    assert [memory[a][1] for a in exits] == TARGET
    permanent = sorted(memory[a][2] for a in exits)
    reads.append([(a, memory[a]) for a in exits])
    final_quad = {(a, memory[a][2]): memory[a][1] for a in exits}
    live = set(final_quad)
    live_at = [set() for _ in reads]
    live_at[-1] = live.copy()
    for t in range(len(products)-1, -1, -1):
        dest = (writes[t], t)
        if dest in live:
            live.remove(dest)
            if not operands[t]:
                live.update((a, b) for a, (_, q, b) in reads[t] if q)
        else:
            products[t] = 0
            operands[t] = ()
        live_at[t] = live.copy()
    assert not live
    suffix_products = {}
    suffix_linear = {}
    peak = (0, 0)
    paid_peak = (0, 0)
    histogram = Counter()
    last_cheap = max((t+1 for t, pair in enumerate(operands)
                      if pair and all(a <= 4 for a, _ in reads[t])), default=-1)
    product_steps = [t for t, product in enumerate(products) if product]
    print('  last three exact products', [
        (t+1, writes[t], tuple(a for a, _ in reads[t])) for t in product_steps[-3:]
    ])
    last_cheap_dst = max((t+1 for t, pair in enumerate(operands)
                          if pair and writes[t] <= 4), default=-1)
    for cut in range(len(reads)-1, -1, -1):
        exposed = {(a, birth): q for group in reads[cut:] for a, (_, q, birth) in group
                   if birth < cut and (a, birth) in live_at[cut] and q}
        cheap = [q for (a, _), q in exposed.items() if a <= 4]
        complete = suffix_products.copy()
        for q in exposed.values():
            insert(complete, q)
        assert len(basis([*complete.values(), *TARGET])) == len(complete)
        after_cheap = basis([*suffix_products.values(), *cheap])
        need = len(basis([*after_cheap.values(), *TARGET])) - len(after_cheap)
        need_without_cheap = len(basis([*suffix_products.values(), *TARGET])) - len(suffix_products)
        assert need <= sum(a > 4 for a, _ in exposed)
        peak = max(peak, (need, cut))
        histogram[need] += 1
        free = basis([*after_cheap.values(),
                      *(q for (_, birth), q in final_quad.items() if birth < cut)])
        paid_need = len(basis([*free.values(), *TARGET])) - len(free)
        paid_live = sum(a > 4 and (a, b) not in final_quad for a, b in exposed)
        assert paid_need <= paid_live
        paid_peak = max(paid_peak, (paid_need, cut))
        if cut in {permanent[6]+1, last_cheap-1, last_cheap, last_cheap_dst-1, last_cheap_dst}:
            assert quotient_pivots(free) == paid_need
            dual = operand_annihilator(suffix_linear)
            free_hull = basis(hull_signature(q, dual) for q in
                              [*cheap, *(q for (_, b), q in final_quad.items() if b < cut)])
            target_hull = basis([*free_hull.values(), *(hull_signature(q, dual) for q in TARGET)])
            hull_need = len(target_hull) - len(free_hull)
            assert hull_need <= paid_need
            high_final = sum(a > 4 and b < cut for a, b in final_quad)
            print(f'  cut {cut}: suffix products {sum(bool(q) for q in products[cut:])},'
                  f' span {len(suffix_products)}, operands rank {len(suffix_linear)},'
                  f' carry rank >= {need_without_cheap}, after cheap >= {need},'
                  f' expensive crossing values {sum(a>4 for a,_ in exposed)},'
                  f' paid required {paid_need}, hull bound {hull_need}, paid live {paid_live},'
                  f' finalized high exits {high_final}')
        if cut:
            insert(suffix_products, products[cut-1])
            for l in operands[cut-1]:
                insert(suffix_linear, l)
    print(f'  peak expensive crossing lower bound {peak[0]} at cut {peak[1]};'
          f' peak paid crossing lower bound {paid_peak[0]} at cut {paid_peak[1]};'
          f' histogram {dict(sorted(histogram.items()))}')


for ir in sys.argv[1:]:
    print(ir)
    audit(ir)
