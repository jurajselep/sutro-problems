"""Exact two-class lifetime coloring for minimizing reads above 25."""
import heapq
from pathlib import Path
import sys

from matmul import score_4x4
from ortools.graph.python import min_cost_flow

def optimize(path):
    inputs, *body, outputs = Path(path).read_text().splitlines()
    addresses = {int(a): i for i, a in enumerate(inputs.split(","))}
    starts = [0]*len(addresses)
    ends = [1]*len(addresses)
    weights = [0]*len(addresses)
    ops = []

    def read(reg, phase):
        v = addresses[reg]
        ends[v] = phase + 1
        weights[v] += 1
        return v

    for t, line in enumerate(body, 1):
        op, args = line.split()
        dst, *srcs = map(int, args.split(","))
        refs = [read(a, 2*t-1) for a in srcs]
        v = len(starts)
        addresses[dst] = v
        starts.append(2*t)
        ends.append(2*t+1)
        weights.append(0)
        ops.append((op, v, refs))
    outs = [read(int(a), 2*len(body)+1) for a in outputs.split(",")]
    done = max(ends)
    transport = min_cost_flow.SimpleMinCostFlow()
    for phase in range(done):
        transport.add_arc_with_capacity_and_unit_cost(phase, phase+1, 25, 0)
    shortcuts = [transport.add_arc_with_capacity_and_unit_cost(a, b, 1, -w)
                 for a,b,w in zip(starts, ends, weights)]
    transport.set_node_supply(0, 25)
    transport.set_node_supply(done, -25)
    assert transport.solve() == transport.OPTIMAL
    cheap = [bool(transport.flow(i)) for i in shortcuts]
    color = {}
    for selected, offset in [(True, 0), (False, 25)]:
        active, available = [], []
        count = 0
        for v,(start, end) in enumerate(zip(starts, ends)):
            if cheap[v] != selected:
                continue
            while active and active[0][0] <= start:
                _, free = heapq.heappop(active)
                heapq.heappush(available, free)
            if available:
                reg = heapq.heappop(available)
            else:
                count += 1
                reg = count + offset
            color[v] = reg
            heapq.heappush(active, (end, reg))
        assert not selected or count <= 25
    def fmt(values):
        return ",".join(str(color[v]) for v in values)
    result = [fmt(range(len(inputs.split(",")))),
              *(f"{op} {fmt([v, *refs])}" for op,v,refs in ops),
              fmt(outs)]
    render = "\n".join(result) + "\n"
    score = score_4x4(render)
    r25 = sum(w for v,w in enumerate(weights) if color[v] > 25)
    assert r25 == sum(weights) + transport.optimal_cost()
    return r25, score, render

if __name__ == "__main__":
    for path in sys.argv[1:]:
        r25, score, ir = optimize(path)
        print(r25, score, path)
        if r25 <= 13:
            Path(f"work/r25_{Path(path).stem}.ir").write_text(ir)
