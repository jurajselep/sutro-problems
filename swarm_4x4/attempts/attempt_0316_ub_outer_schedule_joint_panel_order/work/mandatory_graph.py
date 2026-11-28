"""Capacity bounds using pairwise mandatory overlap of half-open live intervals."""
from pricing import indexed_bits, price


def windows_graph(trace, left, right, extra=()):
    m = right-left
    full = (1 << m)-1
    uses = [0]*trace.n
    dependencies = [0]*m
    for i, op in enumerate(trace.pg.ops[left:right]):
        for v in set(op.srcs):
            uses[v] |= 1 << i
            if trace.birth[v] > left:
                dependencies[i] |= 1 << (trace.birth[v]-left-1)
    for before,after in extra:
        dependencies[after-left] |= 1 << (before-left)
    while True:
        previous = dependencies.copy()
        for i, parents in enumerate(previous):
            for p in indexed_bits(parents):
                dependencies[i] |= previous[p]
            if dependencies[i] >> i & 1:
                return None
        if previous == dependencies:
            break

    successors = [0]*m
    for i, mask in enumerate(dependencies):
        for before in indexed_bits(mask):
            successors[before] |= 1<<i
    graph = [0]*trace.n
    active = []
    for g in (*range(left+1), *range(right,trace.m+1)):
        clipped = [v for v in range(trace.n) if trace.birth[v]<=g<trace.end[v]]
        live = sum(1<<v for v in clipped)
        for v in clipped:
            graph[v] |= live ^ (1<<v)
        active.append(live)
    local = [v for v in range(trace.n) if trace.birth[v]<=right and trace.end[v]>left]
    early = 0
    for v in local:
        if trace.birth[v]<=left:
            early |= 1<<v
    survives = [0]*m
    for v in local:
        for i, after in enumerate(successors):
            if trace.end[v]>right or uses[v]&after:
                survives[i] |= 1<<v
    for v in local:
        born = trace.birth[v]-left-1
        if born<0:
            candidates=sum(1<<u for u in local if u!=v)
        else:
            candidates=survives[born]
        for u in indexed_bits(candidates & ~(1<<v)):
            other=trace.birth[u]-left-1
            if other<0 or survives[other]>>v&1:
                graph[v] |= 1<<u
    assert all(graph[u]>>v&1 for v, neighbors in enumerate(graph) for u in indexed_bits(neighbors))
    return graph


def cliques(graph):
    def visit(chosen, options, used):
        if not options and not used:
            yield chosen
            return
        pivot = max(indexed_bits(options|used), key=lambda v: (graph[v]&options).bit_count())
        candidates = options & ~graph[pivot]
        while candidates:
            bit = candidates & -candidates
            v = bit.bit_length()-1
            yield from visit(chosen|bit,options&graph[v],used&graph[v])
            candidates ^= bit
            options ^= bit
            used |= bit
    yield from visit(0,(1<<len(graph))-1,0)


def unrestricted_bound(trace,left,right,extra=()):
    graph = windows_graph(trace,left,right,extra)
    if graph is None:
        return None,0
    cuts = {clique: list(range(1,16,2))+[trace.n] for clique in cliques(graph)}
    floor, _, _ = price(trace.reads,cuts)
    return floor/1024, len(cuts)
