"""Probe the seventh-write cut while retaining the prefix input coordinates."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path

def basis(vectors):
    pivots = {}
    for v in vectors:
        while v:
            p = v.bit_length()-1
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return tuple(pivots.values())

def kernels(n, codim):
    """Enumerate RREF row spaces of constraints, then bases of their kernels."""
    for pivots in combinations(range(n), codim):
        free = [j for j in range(n) if j not in pivots]
        entries = [(i,j) for i,p in enumerate(pivots) for j in free if j > p]
        for mask in range(1 << len(entries)):
            vectors = {j: 1 << j for j in free}
            for k,(i,j) in enumerate(entries):
                if mask >> k & 1:
                    vectors[j] |= 1 << pivots[i]
            yield tuple(vectors.values())

def contractions(edges, vectors):
    for v in vectors:
        columns = [0]*8
        for t,(i,j) in enumerate(edges):
            if v >> t & 1:
                columns[i] ^= 1 << (4+j)
                columns[4+j] ^= 1 << i
        yield columns

def projected_lower_bound(forms, missing):
    # Images at missing indices are known exactly, since prefix quadratic
    # corrections have no coefficient at those indices.
    known = basis(col for cols in forms for i,col in enumerate(cols) if missing >> i & 1)
    image = basis(col & missing for cols in forms for col in cols)
    return len(known) - len(basis(v & missing for v in known)) + len(image)

@lru_cache(None)
def floor(shape, unanchored, extras):
    rows, cols = shape
    edges = [(i,j) for i in range(4) for j in range(4) if i >= rows or j >= cols]
    missing = sum(1<<i for i in range(rows,4)) | sum(1<<(4+j) for j in range(cols,4))
    minimum = 32
    for vectors in kernels(len(edges), unanchored):
        forms = tuple(contractions(edges, vectors))
        clean = projected_lower_bound(forms, missing)
        dirty = min(projected_lower_bound(forms, missing ^ (1 << i))
                    for i in range(8) if missing >> i & 1) if extras else clean
        minimum = min(minimum, 3*clean + dirty)
    return minimum

LW = (0,8,12,16,16,20,20,24,24,24,28,28,28,32,32,32,32)

def main():
    print("id n4 m4 q4 allowance (gap,q,w1,e,shape,demand,slots) survivors")
    for ind, line in enumerate(Path(__file__).with_name("minimum_439.tsv").read_text().splitlines(), 1):
        _, _, _, n4,m4,q4,*_ = map(int,line.split())
        allowance = 3*n4+m4-56
        trials = []
        for q in range(q4+1):
            for w1 in range(20, allowance+1):
                w2 = allowance-w1
                for e in range(5+q):
                    slots = 4+q+w2-e
                    if LW[10-e] > slots:
                        continue
                    assert w1 <= 21, (ind,q,w1,e)
                    for shape in [(2,4),(3,3)]: # (4,2) is the transpose of (2,4)
                        demand = floor(shape,q,w1-20)
                        trials.append((demand-slots,q,w1,e,shape,demand,slots))
        closest = min(trials)
        survivors = [t for t in trials if t[0] <= 0]
        for trial in survivors:
            # In this equality case the quotient has all eight missing A
            # coordinates, and exact contractions give all 16 B coordinates.
            # Thus L intersect U is precisely B, so the two remaining
            # prefix-rectangle outputs are independent modulo exterior^2 L.
            assert trial == (0,1,20,1,(2,4),24,24), trial
            edges = [(i,j) for i in range(2,4) for j in range(4)]
            for vectors in kernels(8,1):
                forms = tuple(contractions(edges, vectors))
                assert len(basis(cols[i] for cols in forms for i in range(2,4))) == 4
                assert len(basis(cols[j] & 0b1100 for cols in forms for j in range(4,8))) == 2
            assert (10 - len(edges)) > trial[3]
        print(ind,n4,m4,q4,allowance,closest,0,flush=True)

if __name__ == "__main__":
    main()
