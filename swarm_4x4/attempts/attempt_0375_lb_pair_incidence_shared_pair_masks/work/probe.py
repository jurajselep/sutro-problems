from itertools import product

def adjacency(n, edges):
    rows = [0] * n
    active = 0
    for i, j, lit in edges:
        if lit:
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
            active |= (1 << i) | (1 << j)
    return rows, active.bit_count()

def rank(rows):
    basis = {}
    for r in rows:
        while r:
            b = r.bit_length()
            if b not in basis:
                basis[b] = r
                break
            r ^= basis[b]
    return len(basis)

checks = 0
for a, b, dup, zero in product(range(1, 8), range(1, 8), range(2), range(2)):
    n = a+b+2
    edges = [(i, i+1, 1) for i in range(a)]
    edges.extend((i, i+1, 1) for i in range(a+1, n-1))
    if dup:
        edges.extend([(0, 1, 1), (1, 0, 1)])
    if zero:
        edges.append((0, n-1, 0))
    rows, active = adjacency(n, edges)
    vectors = [sum(1<<i for i in range(start, start+length+1, 2))
               for start, length in [(0,a),(a+1,b)] if length%2==0]
    assert all(all((v&r).bit_count()%2==0 for r in rows) for v in vectors)
    assert rank(rows)+len(vectors) == active
    checks += 1
print(f'{checks} two-path inventories, including reversed repeat slots and a dark bridge')
print(f'(37,48): weighted floor {30*(56-48)}, cycle ceiling {9*(2*37-48)}')

# Representatives under invertible binary relabeling of four-bit tags.
def tag_patterns(size, cycle):
    def extend(tags, width):
        if len(tags) == size:
            if not cycle or tags[-1] != tags[0]:
                yield tags
            return
        for tag in range(1, 2**width + (width < 4)):
            if not tags or tag != tags[-1]:
                yield from extend(tags + (tag,), width + (tag == 2**width))
    return extend((), 0)

def mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        if a & 16:
            a ^= 19
        b >>= 1
    return out

multiplication = [[mul(i, j) for j in range(16)] for i in range(16)]
inverse = [0] + [multiplication[i].index(1) for i in range(1, 16)]

def gf_rank(rows):
    basis = {}
    for row in rows:
        row = row[:]
        for i, value in enumerate(row):
            if not value:
                continue
            if i not in basis:
                basis[i] = [multiplication[inverse[value]][r] for r in row]
                break
            row = [v ^ multiplication[value][w] for v, w in zip(row, basis[i])]
    return len(basis)

def record(tags, cycle):
    size = len(tags) if cycle else len(tags) + 1
    slots = [(i, (i+1) % size, t) for i, t in enumerate(tags)]
    inactive_lists = []
    for f in range(1, 16):
        selected = [(i, j, (t & f).bit_count() % 2) for i, j, t in slots]
        mat, active = adjacency(size, selected)
        if rank(mat) != active:
            return False
        seen = {v for i, j, lit in selected if lit for v in (i,j)}
        inactive_lists.append([i for i in range(size) if i not in seen])
    weighted = [[0] * size for _ in range(size)]
    for i, j, tag in slots:
        weighted[i][j] ^= tag
        weighted[j][i] ^= tag
    defect = size - gf_rank(weighted)
    loss = sum(len(inactive) - gf_rank([weighted[i] for i in inactive])
               for inactive in inactive_lists)
    if cycle:
        assert size >= 4 and 30 * defect <= 9 * size + 4 * loss
    else:
        assert len(tags) % 2 and defect == 0 and loss == 0
    return True

for cycle in (False, True):
    for size in range(3 if cycle else 1, 9):
        patterns = list(tag_patterns(size, cycle))
        good = sum(record(tags, cycle) for tags in patterns)
        print(f'{"cycle" if cycle else "path"} {size} edges: {good}/{len(patterns)} pass binary rank, all pass weighted cut')

# Two equal selected slots with reversed endpoints cancel, but both endpoints
# remain in the raw active count. The zero-tag bridge selects no endpoints.
rows, active = adjacency(4, [(0, 1, 1), (1, 0, 1), (1, 2, 0), (2, 3, 1)])
assert rows == [0, 0, 8, 4] and active == 4 and rank(rows) == 2
print('reversed double-slot control: 4 raw active vertices, rank 2, two singleton null blocks')
