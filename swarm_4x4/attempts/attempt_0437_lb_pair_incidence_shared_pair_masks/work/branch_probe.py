"""Worst-case nullity budget after eliminating internal pairs on hub paths."""
from itertools import product

def profiles():
    for l0, l1, cross in product(range(3), range(3), range(5)):
        arms0, arms1 = 4-2*l0-cross, 4-2*l1-cross
        if min(arms0, arms1) < 0:
            continue
        for o0, o1, x, q0, q1 in product(
            range(arms0+1), range(arms1+1), range(cross+1), range(l0+1), range(l1+1)
        ):
            # o counts odd arms; x counts odd cross-hub paths; q counts odd loops.
            # One odd arm per hub may use one edge. Other odd arms use >=3.
            arm_edges = sum(2*(a-o)+3*o-2*bool(o)
                            for a,o in [(arms0,o0),(arms1,o1)])
            cross_edges = 2*(cross-x)+3*x-2*bool(x)
            loop_edges = 4*(l0+l1)-(q0+q1)
            edges = arm_edges+cross_edges+loop_edges
            cycles = l0+l1+max(0,cross-1)
            comps = 1 if cross else 2
            vertices = edges+comps-cycles
            # Reduced graph: two hubs and at most one satellite per odd arm,
            # even loop or even cross-hub path. Even loops may cancel entirely.
            reduced = 2+o0+o1+(cross-x)+(l0-q0)+(l1-q1)
            # A remaining odd arm has a nonzero entry and is exclusive to its hub.
            # An even cross path has a nonzero entry at both hubs.
            shared = cross>x
            rank = 4 if (o0 and o1) or (shared and (o0 or o1)) else (
                2 if o0 or o1 or shared or x==1 else 0)
            deficiency = reduced-rank
            excess = 30*deficiency-9*(2*edges-vertices)
            yield (excess,(l0,l1,cross,o0,o1,x,q0,q1),vertices,edges,
                   deficiency,rank)

if __name__=='__main__':
    rows = list(profiles())
    for name,subset in [('all',rows),('branching components acyclic',
            [r for r in rows if r[1][:2]==(0,0) and r[1][2]<=1])]:
        print(name,len(subset),'max',max(subset))
        print('not separated by 36-unit margin:',sum(r[0]>=36 for r in subset))
        print(*sorted(subset,reverse=True)[:8],sep='\n')

def minimum_graph(data):
    l0,l1,c,o0,o1,x,q0,q1 = data
    edges = []
    order = 2

    def chain(u, v, length):
        nonlocal order
        for _ in range(length-1):
            edges.append((u,order))
            u = order
            order += 1
        edges.append((u,v))

    for hub, loops, odd_loops, odd_arms in ((0,l0,q0,o0),(1,l1,q1,o1)):
        arms = 4-2*loops-c
        sizes = [3]*odd_arms + [2]*(arms-odd_arms)
        if odd_arms:
            sizes[0] = 1
        for length in sizes:
            leaf = order
            order += 1
            chain(hub,leaf,length)
        for length in [3]*odd_loops + [4]*(loops-odd_loops):
            chain(hub,hub,length)
    sizes = [3]*x+[2]*(c-x)
    if x:
        sizes[0] = 1
    for length in sizes:
        chain(0,1,length)
    return order, edges

def gf_mul(a,b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        if a & 16:
            a ^= 19  # X^4+X+1
        b >>= 1
    return out

def rank_checks():
    import random
    rng = random.Random(437)
    mul = [[gf_mul(a,b) for b in range(16)] for a in range(16)]
    inv = [0]+[row.index(1) for row in mul[1:]]
    checks = 0
    for _, shape, n, e, defect, _ in profiles():
        order, edges = minimum_graph(shape)
        assert (order,len(edges)) == (n,e)
        assert len({tuple(sorted(edge)) for edge in edges}) == e
        for j in range(9):
            matrix = [[0]*n for _ in range(n)]
            for u,v in edges:
                matrix[u][v] = matrix[v][u] = 1 if j == 0 else rng.randrange(1,16)
            r = 0
            for k in range(n):
                pivot = next((i for i in range(r,n) if matrix[i][k]),None)
                if pivot is None:
                    continue
                matrix[r], matrix[pivot] = matrix[pivot], matrix[r]
                for i in range(r+1,n):
                    factor = mul[matrix[i][k]][inv[matrix[r][k]]]
                    if factor:
                        for h in range(k,n):
                            matrix[i][h] ^= mul[factor][matrix[r][h]]
                r += 1
            assert n-r <= defect, (shape,r,defect)
            checks += 1
    print("GF(16) weighted graph rank checks:",checks)

if __name__ == '__main__':
    rank_checks()
