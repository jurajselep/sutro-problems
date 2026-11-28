"""Exhaustively scan two last-write cuts on the frozen IR over GF(2)."""
from functools import cache
from itertools import combinations
from pathlib import Path
from sys import argv

IR = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parent.parent / 'candidate/best_4x4.ir'
lines = IR.read_text().splitlines()
inputs, outputs = (list(map(int, line.split(','))) for line in (lines[0], lines[-1]))
values = [(addr, -1, 1 << col, frozenset()) for col, addr in enumerate(inputs)]
current = dict(zip(inputs, range(32)))
ops = []
for time, line in enumerate(lines[1:-1]):
    kind, arg = line.split()
    dest, *sources = map(int, arg.split(','))
    args = tuple(current[a] for a in sources)
    u = values[args[0]]
    if kind == 'mul':
        v = values[args[1]]
        edges = set()
        for a in range(32):
            for b in range(32):
                if a != b and u[2] >> a & 1 and v[2] >> b & 1:
                    edges.symmetric_difference_update([tuple(sorted((a,b)))])
        linear, quad = 0, frozenset(edges)
    elif kind == 'copy':
        linear, quad = u[2:]
    else:
        v = values[args[1]]
        linear, quad = u[2]^v[2], u[3]^v[3]
    ops.append((kind,args))
    current[dest] = len(values)
    values.append((dest,time,linear,quad))

final = [current[a] for a in outputs]
for idx, node in enumerate(final):
    row, col = divmod(idx, 4)
    assert values[node][2:] == (0, frozenset((4*row+k,16+4*k+col) for k in range(4)))

cuts = [0] + sorted(values[node][1]+1 for node in final) + [len(ops)]
CAPS = (4,9,16,25)
RECTS = [(sum(1 << (4*r+c) for r in range(4) for c in range(4)
              if rows >> r & 1 and cols >> c & 1),
          4*(rows.bit_count()+cols.bit_count()))
         for rows in range(16) for cols in range(16)]

@cache
def slice_at(node, quad, lo):
    _, time, linear, form = values[node]
    if time < lo:
        if not (form if quad else linear):
            return frozenset(), frozenset()
        return ((frozenset(), frozenset({node})) if quad
                else (frozenset({node}), frozenset()))
    kind, args = ops[time]
    if kind == 'mul' and not quad:
        return frozenset(), frozenset()
    entries = [slice_at(arg, quad and kind != 'mul', lo) for arg in args]
    return tuple(frozenset().union(*(e[j] for e in entries)) for j in (0,1))

@cache
def carried_quad(node, lo):
    _, time, _, form = values[node]
    if time < lo:
        return form
    kind, args = ops[time]
    if kind == 'mul':
        return frozenset()
    if kind == 'copy':
        return carried_quad(args[0], lo)
    return carried_quad(args[0], lo) ^ carried_quad(args[1], lo)


def contraction_rows(edges):
    rows = [0] * 32
    for a,b in edges:
        rows[a] ^= 1 << b
        rows[b] ^= 1 << a
    return rows


def common_row_kernel(quads):
    """Basis of linear combinations of rows killing every entry quad."""
    stacked = [0] * 32
    for block,quad in enumerate(quads):
        for row, coeffs in enumerate(contraction_rows(quad)):
            stacked[row] |= coeffs << (32*block)
    pivots = {}
    for row, x in enumerate(stacked):
        mask = 1 << row
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = (x, mask)
                break
            xp, mp = pivots[k]
            x ^= xp
            mask ^= mp
        if not x:
            yield mask


def apply_rows(rows, mask):
    vector = 0
    while mask:
        bit = mask & -mask
        vector ^= rows[bit.bit_length() - 1]
        mask ^= bit
    return vector


def rank(vectors):
    pivots = {}
    for x in vectors:
        while x:
            p = x.bit_length()
            if p not in pivots:
                pivots[p] = x
                break
            x ^= pivots[p]
    return len(pivots)

@cache
def interval(i,j):
    lo, hi = cuts[i], cuts[j]
    selected = [(k,node) for k,node in enumerate(final) if lo <= values[node][1] < hi]
    ls, qs, units, kernel, residual = set(),set(),set(),set(),set()
    for _,node in selected:
        linear, quad = slice_at(node, True, lo)
        ls.update(linear)
        qs.update(quad)
        forms = [values[entry][3] for entry in sorted(quad)]
        rows = contraction_rows(values[node][3])
        kernel.update(apply_rows(rows, mask) for mask in common_row_kernel(forms))
        residual.update(contraction_rows(values[node][3] ^ carried_quad(node, lo)))
        occupied = {v for form in forms for edge in form for v in edge}
        for a,b in values[node][3]:
            if a not in occupied:
                units.add(1 << b)
            if b not in occupied:
                units.add(1 << a)
    mask = sum(1 << k for k,_ in selected)
    # Same shape lower bound with all newly finalized targets selected.
    dim = min(dim for rect,dim in RECTS if (mask & ~rect).bit_count() <= len(qs))
    scores = []
    for s in CAPS:
        free = [values[v][2] for v in ls if values[v][0] <= s or values[v][3]]
        paid = sum(values[v][0] > s and not values[v][3] for v in ls)
        raw = sum(values[v][0] > s and not values[v][3]
                  for _, args in ops[lo:hi] for v in args)
        shape = max(0, dim-len(free))
        localized = rank([*free,*units])-rank(free)
        any_row = rank([*free,*kernel])-rank(free)
        exact = rank([*free,*residual])-rank(free)
        assert localized <= any_row <= exact and max(shape,exact) <= paid <= raw, (i,j,s)
        scores.append((shape,localized,any_row,exact,max(shape,exact),paid,raw))
    return scores

best = [[(-1,None)]*6 for _ in CAPS]
hist = [0]*4
joint = [(-1,None)]*6
kernel_gain = [0]*4
residual_gain = [0]*4
for a,b in combinations(range(1,17),2):
    scores = list(zip(*(interval(i,j) for i,j in ((0,a),(a,b),(b,17)))))
    totals = [tuple(map(sum,zip(*score))) for score in scores]
    for k,(shape,localized,any_row,exact,mixed,paid,raw) in enumerate(totals):
        hist[k] += mixed > shape
        kernel_gain[k] += any_row > localized
        residual_gain[k] += exact > any_row
        for level,amount in enumerate((shape,localized,any_row,exact,mixed,paid)):
            best[k][level] = max(best[k][level],(amount,(a,b)))
    for level in range(6):
        joint[level] = max(joint[level], (sum(t[level] for t in totals),(a,b)))
print(IR.name)
for k,s in enumerate(CAPS):
    print(f'S={s} shape/single/kernel/exact/max/paid best {best[k]} actual {interval(0,17)[k][-1]} shape gains {hist[k]}/120 kernel gains {kernel_gain[k]}/120 residual gains {residual_gain[k]}/120')
print(f'common pair summed thresholds (shape/single/kernel/exact/max/paid) {joint}')

interior = max(
    (sum(interval(i,j)[k][4] for i,j in ((0,a),(a,b),(b,17)) for k in range(len(CAPS))), (a,b))
    for a,b in combinations(range(1,16),2)
)
print(f'best pair with outputs in all three intervals {interior}')


def exact_certificate(i, j, threshold):
    lo, hi = cuts[i], cuts[j]
    targets = [(k, node) for k, node in enumerate(final) if lo <= values[node][1] < hi]
    linear_entries = set().union(*(slice_at(node, True, lo)[0] for _, node in targets))
    free = [values[v][2] for v in sorted(linear_entries)
            if values[v][0] <= threshold or values[v][3]]
    basis, witnesses = {}, []

    def reduce(vec):
        signature = 0
        while vec:
            bit = vec.bit_length()
            if bit not in basis:
                break
            old, tags = basis[bit]
            vec ^= old
            signature ^= tags
        return vec, signature

    for vec in free:
        residual, _ = reduce(vec)
        if residual:
            basis[residual.bit_length()] = residual, 0

    for out, node in targets:
        for row, vec in enumerate(contraction_rows(values[node][3] ^ carried_quad(node, lo))):
            residual, signature = reduce(vec)
            if residual:
                new_tag = 1 << len(witnesses)
                basis[residual.bit_length()] = residual, signature ^ new_tag
                witnesses.append((out, row, vec))

    # Extend the basis to obtain linear functionals on the whole 32-space.
    for col in range(32):
        residual, _ = reduce(1 << col)
        if residual:
            basis[residual.bit_length()] = residual, 0
    unit_tags = [reduce(1 << col)[1] for col in range(32)]
    evaluations = [sum(1 << col for col, tags in enumerate(unit_tags) if tags >> idx & 1)
                   for idx in range(len(witnesses))]
    assert all((f & vec).bit_count() % 2 == 0 for f in evaluations for vec in free)
    assert all((f & vec).bit_count() % 2 == (idx == w)
               for idx,f in enumerate(evaluations) for w,(_,_,vec) in enumerate(witnesses))
    assert len(witnesses) == interval(i,j)[CAPS.index(threshold)][3]
    return [(out,row) for out,row,_ in witnesses], evaluations


a,b = interior[1] if interior[0] == joint[3][0] else joint[3][1]
print('per-interval exact certificate sizes at each threshold',
      [(s, [len(exact_certificate(i,j,s)[0]) for i,j in ((0,a),(a,b),(b,17))]) for s in CAPS])
