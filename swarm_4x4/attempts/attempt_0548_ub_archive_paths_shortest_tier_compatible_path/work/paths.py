"""Shortest path across any number of exact-polynomial, equal-address-tier seams."""
import argparse
from array import array
from collections import defaultdict
from functools import lru_cache
import heapq
import json
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
ARCHIVE = next(WORK.parents[1].glob("attempt_0546_ub_archive_splice_*/work"))
sys.path.insert(0, str(ARCHIVE))
from splice import ATTEMPTS, CELLS, TIERS, TRANSFORMS, canonical, trace, value, score_4x4

TIER = [0, *map(int, TIERS)]


def interfaces(program, symmetries):
    inputs, ops, outputs = program
    required = [set(outputs)]
    for _, dest, sources in reversed(ops):
        required.append((required[-1] - {dest}) | set(sources))
    mem = {a: index for index, a in enumerate(inputs, 1)}
    states = []
    for i in range(len(ops)+1):
        state = sorted(((mem[a] << 3) + TIER[a] - 1, a) for a in required[-1-i])
        symmetry = 0
        if symmetries:
            labels, order, symmetry = canonical(tuple(tag >> 3 for tag, _ in state))
            state = [((label << 3) | (state[j][0] & 7), state[j][1]) for label, j in zip(labels, order)]
        states.append((state, symmetry))
        if i < len(ops):
            op, dst, srcs = ops[i]
            mem[dst] = value(op, [mem[s] for s in srcs])
    return states


def rebuild(files, path, symmetries):
    @lru_cache(maxsize=32)
    def get(n):
        prog = trace(ATTEMPTS / files[n])
        return prog, interfaces(prog, symmetries)

    def emit(items):
        return ",".join(str(layout[a]) for a in items)

    first, marker = path[0]
    assert marker == -1
    prog, cuts = get(first)
    layout = {a: a for a in CELLS}
    lines = [emit(prog[0])]
    previous, old_frame = cuts[0]
    meaning = list(range(288))
    for n, step in path[1:]:
        prog, cuts = get(n)
        fresh, new_frame = cuts[step]
        if previous is not fresh:
            assert [tag for tag, _ in previous] == [tag for tag, _ in fresh]
            if old_frame != new_frame:
                # Both maps carry local labels to the same seam coordinates.
                # Carry the new program's labels into the prefix's global frame.
                inverse = [0] * 288
                for local, common in enumerate(TRANSFORMS[old_frame]):
                    if common:
                        inverse[common] = local
                meaning = [meaning[inverse[common]] for common in TRANSFORMS[new_frame]]
            mapping = {new: layout[old] for (_, old), (_, new) in zip(previous, fresh)}
            unused = set(CELLS) - set(mapping.values())
            for tier in range(1,9):
                free = sorted(a for a in unused if TIER[a] == tier)
                unbound = [a for a in CELLS if TIER[a] == tier and a not in mapping]
                assert len(unbound) == len(free)
                mapping.update(zip(unbound, free))
            layout = mapping
        if step == len(prog[1]):
            outputs = sorted((meaning[32+16*i+15], a) for i, a in enumerate(prog[2]))
            lines.append(emit([a for _,a in outputs]))
        else:
            op, dst, srcs = prog[1][step]
            lines.append(op + " " + emit([dst, *srcs]))
            previous, old_frame = cuts[step+1]
    return "\n".join(lines) + "\n"


def main(cap, symmetries):
    rows = json.loads((ARCHIVE / "census.json").read_text())
    files = [p for cost, p in rows if cost <= cap]
    source, sink = 0, 1
    ids = {}
    edges = [{}, {}]
    skipped = cuts_seen = 0

    def connect(u, v, cost, n, step):
        current = edges[u].get(v)
        if current is None or cost < current[0]:
            edges[u][v] = (cost, n, step)

    for n, p in enumerate(files):
        try:
            program = trace(ATTEMPTS / p)
            states = interfaces(program, symmetries)
        except (KeyError, ValueError):
            skipped += 1
            continue
        chain = []
        for state, _ in states:
            key = array("H", (t for t, _ in state)).tobytes()
            v = ids.setdefault(key, len(edges))
            if v == len(edges):
                edges.append({})
            chain.append(v)
        cuts_seen += len(chain)
        connect(source, chain[0], 0, n, -1)
        for k, (_, _, srcs) in enumerate(program[1]):
            connect(chain[k], chain[k+1], sum(TIER[a] for a in srcs), n, k)
        connect(chain[-1], sink, sum(TIER[a] for a in program[2]), n, len(program[1]))
        if (n+1) % 2000 == 0:
            print("indexed", n+1, "states", len(edges), flush=True)
    del ids
    queue = [(0, source)]
    distance = {source: 0}
    prev = {}
    while queue:
        cost, u = heapq.heappop(queue)
        if cost != distance[u]:
            continue
        if u == sink:
            break
        for v, (weight, n, step) in edges[u].items():
            new = cost+weight
            if new < distance.get(v, float("inf")):
                distance[v] = new
                prev[v] = (u, n, step)
                heapq.heappush(queue, (new,v))
    path = []
    node = sink
    while node != source:
        node, n, step = prev[node]
        path.append((n, step))
    path.reverse()
    ir = rebuild(files, path, symmetries)
    exact = score_4x4(ir)
    assert exact == distance[sink]
    evidence = dict(programs=len(files)-skipped, skipped=skipped, cuts=cuts_seen, nodes=len(edges),
                    edges=sum(map(len,edges)), best=exact, files_in_witness=len({n for n,_ in path}))
    print(json.dumps(evidence), flush=True)
    run = f"{cap}-sym" if symmetries else str(cap)
    (WORK / f"result-{run}.json").write_text(json.dumps(dict(evidence, path=[(files[n],k) for n,k in path])))
    (WORK / f"shortest-{run}.ir").write_text(ir)
    candidate = WORK.parent / "candidate/best_4x4.ir"
    if exact < score_4x4(candidate.read_text()):
        candidate.write_text(ir)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--cap", required=True, type=int)
    parser.add_argument("--symmetries", action="store_true")
    args = parser.parse_args()
    main(args.cap, args.symmetries)
