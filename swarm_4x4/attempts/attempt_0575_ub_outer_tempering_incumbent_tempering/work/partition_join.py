"""Search archive joins that preserve each output's accumulated sum."""
from array import array
from collections import Counter, defaultdict
from functools import lru_cache
import argparse
import heapq
import json
from math import isqrt
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
ARCHIVE = next(ATTEMPTS.glob("attempt_0546_ub_archive_splice_*/work"))
sys.path.insert(0, str(ARCHIVE))
from splice import trace, value, score_4x4

TIER = [0] + [1 + isqrt(a - 1) for a in range(1, 65)]
CELLS = range(1, 65)
FULL = (1 << 64) - 1
INF = 10**9


def abstract(tag):
    polynomial = tag >> 3
    if polynomial <= 32:
        return tag
    output = (polynomial - 32) // 16
    return ((33 + output) << 3) | (tag & 7)


def interfaces(program):
    inputs, ops, outputs = program
    if len(set(inputs)) != 32 or len(set(outputs)) != 16:
        raise ValueError("invalid interface")
    live = set(outputs)
    needed = [None] * (len(ops) + 1)
    needed[-1] = live
    for i in range(len(ops) - 1, -1, -1):
        _, dest, sources = ops[i]
        live = (live - {dest}) | set(sources)
        needed[i] = live

    memory = {addr: index for index, addr in enumerate(inputs, 1)}
    used = set()
    built = 0
    cuts = []
    for i, required in enumerate(needed):
        exact = sorted((memory[a] * 8 + TIER[a] - 1, a) for a in required)
        cuts.append((built, exact))
        if i == len(ops):
            break
        op, dst, sources = ops[i]
        operands = [memory[a] for a in sources]
        for atom in operands:
            if atom > 32:
                if op != "add" or atom in used:
                    raise ValueError("quadratic value copied or consumed twice")
                used.add(atom)
        result = value(op, operands)
        if op == "mul":
            output, mask = divmod(result - 32, 16)
            bit = mask << (4 * output)
            if built & bit:
                raise ValueError("repeated product")
            built |= bit
        if dst not in needed[i + 1]:
            raise ValueError("dead instruction")
        memory[dst] = result

    if built != FULL or any(memory[a] != 47 + 16*i or memory[a] in used
                           for i, a in enumerate(outputs)):
        raise ValueError("incorrect output")
    return cuts


class Graph:
    def __init__(self, files):
        self.files = files
        self.classes = array("I", [0, 1])
        self.members = array("I", [1, 1])
        self.partitions = array("I", [0, 0])
        self.links = []
        self.cuts = self.skipped = 0
        exact_ids = {}
        quotient_ids = {}
        partition_ids = {}
        arcs = {}
        for n, path in enumerate(files):
            try:
                prog = trace(path)
                cuts = interfaces(prog)
            except (KeyError, ValueError):
                self.skipped += 1
                continue
            chain = []
            for built, entries in cuts:
                tags = [tag for tag, _ in entries]
                # An exact state determines the built mask by the partition invariant.
                enc = array("H", tags).tobytes()
                exact = exact_ids.get(enc)
                if exact is None:
                    exact = len(self.classes)
                    exact_ids[enc] = exact
                    key = built.to_bytes(8, "little") + array("H", sorted(map(abstract, tags))).tobytes()
                    quotient = quotient_ids.get(key)
                    if quotient is None:
                        quotient = len(self.members)
                        quotient_ids[key] = quotient
                        self.members.append(0)
                    self.members[quotient] += 1
                    self.classes.append(quotient)
                    partition = array("H", (t >> 3 for t in tags if t >> 3 > 32)).tobytes()
                    self.partitions.append(partition_ids.setdefault(partition, len(partition_ids) + 1))
                chain.append(exact)

            self.cuts += len(chain)
            weights = [0, *(sum(TIER[a] for a in srcs) for _, _, srcs in prog[1]),
                       sum(TIER[a] for a in prog[2])]
            for step, (a, b, cost) in enumerate(zip([0, *chain], [*chain, 1], weights), -1):
                key = (a << 32) | b
                old = arcs.get(key)
                if old is None:
                    arcs[key] = len(self.links)
                    self.links.append((a, b, cost, n, step))
                elif cost < self.links[old][2]:
                    self.links[old] = (a, b, cost, n, step)
            if (n + 1) % 2000 == 0:
                print("indexed", n+1, len(exact_ids), len(quotient_ids), flush=True)

    def distances(self, quotient, reverse=False):
        ids = self.classes if quotient else range(len(self.classes))
        count = len(self.members) if quotient else len(ids)
        adjacency = [[] for _ in range(count)]
        for index, (a, b, _, _, _) in enumerate(self.links):
            adjacency[ids[b if reverse else a]].append(index)
        start = int(reverse)
        distance = array("I", [INF]) * count
        prev = array("i", [-1]) * count
        distance[start] = 0
        queue = [(0, start)]
        while queue:
            charge, u = heapq.heappop(queue)
            if charge != distance[u]:
                continue
            for index in adjacency[u]:
                a, b, cost, _, _ = self.links[index]
                v = ids[a if reverse else b]
                total = charge + cost
                if total < distance[v]:
                    distance[v] = total
                    prev[v] = index
                    heapq.heappush(queue, (total, v))
        return distance, prev

    def path(self, u, prev, quotient, reverse=False):
        ids = self.classes if quotient else range(len(self.classes))
        edges = []
        while u != int(reverse):
            index = prev[u]
            assert index >= 0
            edge = self.links[index]
            edges.append(edge)
            u = ids[edge[int(reverse)]]
        return edges if reverse else edges[::-1]

    def marked_choices(self, left, right, cap):
        incoming = {}
        outgoing = {}
        for index, (a, b, cost, _, _) in enumerate(self.links):
            u, v = self.classes[a], self.classes[b]
            if self.members[v] > 1:
                new = (left[u] + cost, index)
                if new < incoming.get(b, (INF, -1)):
                    incoming[b] = new
            if self.members[u] > 1:
                new = (right[v] + cost, index)
                if new < outgoing.get(a, (INF, -1)):
                    outgoing[a] = new
        by_class = defaultdict(list)
        for a, (cost, index) in outgoing.items():
            by_class[self.classes[a]].append((cost, a, index))
        for choices in by_class.values():
            choices.sort()
        for b, (cost, incoming_index) in incoming.items():
            for tail, a, outgoing_index in by_class[self.classes[b]]:
                if cost + tail > cap:
                    break
                if a != b:
                    yield cost + tail, incoming_index, outgoing_index

    @lru_cache(maxsize=64)
    def archived(self, n):
        prog = trace(self.files[n])
        return prog, interfaces(prog)

    def path_through(self, entry, exit, prev, succ):
        x, y = self.links[entry], self.links[exit]
        return (self.path(self.classes[x[0]], prev, True) + [x, y]
                + self.path(self.classes[y[1]], succ, True, reverse=True))

    def rebuild(self, edges):
        _, _, _, first, marker = edges[0]
        assert marker == -1
        prog, cuts = self.archived(first)
        lines = [",".join(map(str, prog[0]))]
        prior = cuts[0]
        layout = {a: a for a in CELLS}
        switches = []
        for _, _, _, n, step in edges[1:]:
            prog, cuts = self.archived(n)
            fresh = cuts[step]
            if prior is not fresh:
                old_built, old_exact = prior
                new_built, new_exact = fresh
                assert old_built == new_built
                old = sorted((abstract(t), a) for t, a in old_exact)
                new = sorted((abstract(t), a) for t, a in new_exact)
                assert [t for t, _ in old] == [t for t, _ in new]
                if [t for t, _ in old_exact] != [t for t, _ in new_exact]:
                    switches.append(dict(step=len(lines)-1, into=str(self.files[n]), offset=step,
                                         old=old_exact, new=new_exact))
                mapping = {b: layout[a] for (_, a), (_, b) in zip(old, new)}
                unused = set(CELLS) - set(mapping.values())
                for tier in range(1, 9):
                    free = sorted(a for a in unused if TIER[a] == tier)
                    unbound = [a for a in CELLS if TIER[a] == tier and a not in mapping]
                    mapping.update(zip(unbound, free, strict=True))
                layout = mapping
            if step == len(prog[1]):
                lines.append(",".join(str(layout[a]) for a in prog[2]))
            else:
                op, dst, sources = prog[1][step]
                lines.append(op + " " + ",".join(str(layout[a]) for a in (dst, *sources)))
                prior = cuts[step + 1]
        return "\n".join(lines) + "\n", switches


def recolor(graph, choices, prev, succ, count, label):
    sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0062_ub_outer_tempering_*/work"))))
    from exact_alloc import emit_ir_from_ssa, extract_liveness_and_cliques, parse_ir_to_ssa, solve_tier_exact

    tested = set()
    metrics = Counter()
    best = INF
    for raw, i, j in choices:
        ir, switches = graph.rebuild(graph.path_through(i, j, prev, succ))
        trace_ssa, _ = parse_ir_to_ssa(ir)
        _, _, _, weights, cliques, _ = extract_liveness_and_cliques(trace_ssa)
        signature = (tuple(weights), tuple(sorted(map(tuple, cliques))))
        if signature in tested:
            continue
        tested.add(signature)
        assign, cost, exact = solve_tier_exact(trace_ssa, max_tier=8, time_limit=2)
        metrics[(raw, cost if cost < INF else None, exact)] += 1
        if exact and cost < best:
            best = cost
            new_ir = emit_ir_from_ssa(trace_ssa, assign)
            assert score_4x4(new_ir) == cost
            (WORK/f"colored-{label}.ir").write_text(new_ir)
            print("colored best", raw, cost, len(tested), flush=True)
        if assign is not None and cost < 665:
            new_ir = emit_ir_from_ssa(trace_ssa, assign)
            assert score_4x4(new_ir) == cost
            path = WORK/f"improvement-{label}-{cost}.ir"
            path.write_text(new_ir)
            print("verified improvement", path, flush=True)
            break
        if len(tested) % 100 == 0:
            print("colored progress", len(tested), "raw cost", raw, flush=True)
        if len(tested) == count:
            break
    data = dict(cases=len(tested), results=[[*key, n] for key, n in metrics.items()])
    (WORK/f"color-{label}.json").write_text(json.dumps(data, indent=2) + "\n")
    print("colored", json.dumps(data), flush=True)


def main(limit, color, seam_cap, regroup_color):
    rows = json.loads((ARCHIVE / "census.json").read_text())
    files = [WORK / "frozen.ir"] + [ATTEMPTS / p for score,p in rows if score <= 2000][:limit]
    graph = Graph(files)
    exact, _ = graph.distances(False)
    left, prev = graph.distances(True)
    right, succ = graph.distances(True, reverse=True)
    marks = sorted(graph.marked_choices(left, right, seam_cap))
    regrouped = [choice for choice in marks
                 if graph.partitions[graph.links[choice[1]][1]]
                 != graph.partitions[graph.links[choice[2]][0]]]
    candidates = {"shortest": (left[1], graph.path(1, prev, True))}
    if marks:
        marked, entry, exit = marks[0]
        candidates["marked"] = marked, graph.path_through(entry, exit, prev, succ)
    if regrouped:
        cost, entry, exit = regrouped[0]
        candidates["regrouped"] = cost, graph.path_through(entry, exit, prev, succ)
    evidence = dict(programs=len(files)-graph.skipped, skipped=graph.skipped, cuts=graph.cuts,
                    exact_states=len(graph.classes)-2, quotient_states=len(graph.members)-2,
                    merged_classes=sum(n>1 for n in graph.members), edges=len(graph.links),
                    exact_best=exact[1], marked_pairs_at_cap=len(marks), regrouped_pairs_at_cap=len(regrouped),
                    marked_cap=seam_cap)
    for name, (cost, edges) in candidates.items():
        ir, switches = graph.rebuild(edges)
        assert score_4x4(ir) == cost
        if name in ("marked", "regrouped"):
            assert switches
        if name == "regrouped":
            def masks(interface):
                return sorted(tag >> 3 for tag, _ in interface if tag >> 3 > 32)
            assert any(masks(s["old"]) != masks(s["new"]) for s in switches)
        (WORK/f"{name}-{limit}.ir").write_text(ir)
        evidence[name] = dict(score=cost, switches=switches, files=len({edge[3] for edge in edges}))
    (WORK/f"partition-{limit}.json").write_text(json.dumps(evidence, indent=2) + "\n")
    print(json.dumps({k:({**v, "switches":len(v["switches"])} if isinstance(v,dict) else v)
                      for k,v in evidence.items()}), flush=True)

    if color:
        recolor(graph, marks, prev, succ, color, limit)
    if regroup_color:
        # Round-robin through integer cost strata to test the observed variety.
        by_cost = defaultdict(list)
        for entry in regrouped:
            by_cost[entry[0]].append(entry)
        interleaved = sorted((index, cost, choice)
                             for cost, entries in by_cost.items()
                             for index, choice in enumerate(entries))
        recolor(graph, (choice for _, _, choice in interleaved), prev, succ,
                regroup_color, f"{limit}-regrouped")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("limit", type=int)
    parser.add_argument("--color", type=int, default=0)
    parser.add_argument("--regroup-color", type=int, default=0)
    parser.add_argument("--seam-cap", type=int, default=675)
    args = parser.parse_args()
    main(args.limit, args.color, args.seam_cap, args.regroup_color)
