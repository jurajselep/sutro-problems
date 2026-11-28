"""Independently verify a cut transfer and find vertex-disjoint paths."""
from collections import deque
import json
from pathlib import Path
import sys

from flow import rank

def transfer(ir, cut):
    inputs, *body, outputs = Path(ir).read_text().splitlines()
    mem = {int(a): i for i, a in enumerate(inputs.split(","))}
    address = list(mem)
    instructions = []
    for line in body:
        op, arg = line.split()
        d, *srcs = map(int, arg.split(","))
        rs = [mem[a] for a in srcs]
        mem[d] = len(address)
        address.append(d)
        instructions.append((op, rs, mem[d]))
    terminal = [mem[int(a)] for a in outputs.split(",")]
    boundary = cut + 32
    wires = {i: 1 << i for i in range(boundary)}
    arcs = []
    observations = []
    for op, rs, dst in instructions[cut:]:
        if op == "mul":
            observations.extend(rs)
            wires[dst] = 0
        else:
            result = 0
            for src in rs:
                arcs.append((src, dst))
                result ^= wires[src]
            wires[dst] = result
    observations.extend(terminal)
    cheap_mask = sum(1 << i for i in range(boundary) if address[i] <= 25)
    rows = [wires[node] for node in observations]
    return boundary, len(address), observations, arcs, rows, cheap_mask

def disjoint_paths(boundary, size, observations, arcs):
    start, end = 2 * size, 2 * size + 1
    graph = [{} for _ in range(end + 1)]
    originals = []
    def edge(u, v):
        if v not in graph[u]:
            originals.append((u, v))
            graph[u][v] = 1
            graph[v][u] = 0
    for v in range(size):
        edge(2*v, 2*v+1)
    for v in range(boundary):
        edge(start, 2*v)
    for v in observations:
        edge(2*v+1, end)
    for u, v in arcs:
        edge(2*u+1, 2*v)
    while True:
        prev = {start: None}
        queue = deque([start])
        while queue and end not in prev:
            u = queue.popleft()
            for v, cap in graph[u].items():
                if cap and v not in prev:
                    prev[v] = u
                    queue.append(v)
        if end not in prev:
            break
        v = end
        while v != start:
            u = prev[v]
            graph[u][v] -= 1
            graph[v][u] += 1
            v = u
    flow = {u: v for u,v in originals if not graph[u][v] and u != start}
    paths = []
    for v, cap in graph[start].items():
        if not cap:
            path = []
            while v != end:
                if v % 2 == 0:
                    path.append(v//2)
                v = flow[v]
            paths.append(path)
    assert len({v for path in paths for v in path}) == sum(map(len, paths))
    allowed, sinks = set(arcs), set(observations)
    for path in paths:
        assert path[0] < boundary and path[-1] in sinks
        assert all((u,v) in allowed for u,v in zip(path, path[1:]))
    return paths

def probe(path, cut):
    boundary, size, observations, arcs, rows, cheap_mask = transfer(path, cut)
    paths = disjoint_paths(boundary, size, observations, arcs)
    demand = rank(rows)
    cheap = rank(r & cheap_mask for r in rows)
    assert demand <= len(paths)
    return dict(path=path, cut=cut, rank=demand, cheap_rank=cheap,
                above25=demand-cheap, vertex_paths=len(paths), paths=paths)

if __name__ == "__main__":
    results = [probe(path, int(cut)) for path, cut in zip(sys.argv[1::2], sys.argv[2::2])]
    print(json.dumps(results, indent=2))
