import itertools

def canon(adj):
    n = len(adj)
    def refine(parts):
        while True:
            masks = [sum(1 << i for i in p) for p in parts]
            new = []
            for part in parts:
                groups = {}
                for i in part:
                    key = tuple((adj[i]&m).bit_count() for m in masks)
                    groups.setdefault(key, []).append(i)
                new.extend(groups[k] for k in sorted(groups))
            if len(new) == len(parts):
                return parts
            parts = new
    def visit(parts):
        parts = refine(parts)
        for j, p in enumerate(parts):
            if len(p)>1:
                return min(visit(parts[:j]+[[i], [k for k in p if k!=i]]+parts[j+1:]) for i in p)
        order = [p[0] for p in parts]
        return tuple(sum(1<<j for j in range(n) if adj[i]>>order[j]&1) for i in order)
    return visit([list(range(n))])

def edges(adj):
    return [(i,j) for i in range(len(adj)) for j in range(i) if adj[i]>>j&1]

def small_graphs(nmax):
    tier = {(0,)}
    for n in range(1, nmax):
        nxt = set()
        for g in tier:
            spare = [i for i in range(n) if g[i].bit_count()<3]
            operations = [(False, (i,)) for i in spare]
            operations += [(False, pair) for pair in itertools.combinations(spare, 2)]
            operations += [(True, pair) for pair in edges(g)]
            for delete, endpoints in operations:
                h = list(g) + [sum(1<<i for i in endpoints)]
                if delete:
                    a,b = endpoints
                    h[a] ^= 1<<b
                    h[b] ^= 1<<a
                for i in endpoints:
                    h[i] |= 1<<n
                if sum(x.bit_count() == 3 for x in h) <= 4:
                    nxt.add(canon(h))
        if n==3:
            nxt.add((14,13,11,7))
        tier = nxt
        yield n + 1, tier

def unique_rank(adj):
    n = len(adj)
    counts = [1] + [0]*((1<<n)-1)
    rank = 0
    for s in range(1, 1<<n):
        size = s.bit_count()
        if size % 2:
            continue
        first = (s & -s).bit_length()-1
        tail = s ^ (1<<first)
        partners = tail & adj[first]
        while partners and counts[s] < 2:
            bit = partners & -partners
            counts[s] += counts[tail ^ bit]
            partners ^= bit
        if counts[s] == 1:
            rank = max(rank, size)
    return rank

def remaining():
    for n, graphs in small_graphs(10):
        for g in sorted(graphs):
            b = sum(x.bit_count() == 3 for x in g)
            if not b:
                continue
            m = len(edges(g))
            delta = n - unique_rank(g)
            gap = 10*delta-3*(2*m-n)-6*b
            if gap > 0:
                yield g, delta, b, (gap+5)//6

def has_shared_leaf_neighbor(adj):
    leaves = sum(1 << i for i, row in enumerate(adj) if row.bit_count() == 1)
    return any((row & leaves).bit_count() >= 2 for row in adj)

def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            p = row.bit_length() - 1
            if p in pivots:
                row ^= pivots[p]
            else:
                pivots[p] = row
                break
    return len(pivots)

def check_paired_cycles():
    for n in (4, 6):
        for paired_bits in itertools.product((0, 1), repeat=n // 2):
            rows = [0] * n
            for i in range(n):
                if paired_bits[i // 2]:
                    j = (i + 1) % n
                    rows[i] ^= 1 << j
                    rows[j] ^= 1 << i
            if any(paired_bits):
                assert sum(bool(row) for row in rows) - binary_rank(rows) >= 1

if __name__ == '__main__':
    check_paired_cycles()
    count = 0
    for g, delta, b, min_loss in remaining():
        assert has_shared_leaf_neighbor(g)
        print(len(g), len(edges(g)), b, delta, min_loss, edges(g))
        count += 1
    print(f'{count} exceptional branch shapes, all excluded by the shared-leaf charge')
    print('All nonempty paired patterns on four- and six-cycles incur binary defect')
