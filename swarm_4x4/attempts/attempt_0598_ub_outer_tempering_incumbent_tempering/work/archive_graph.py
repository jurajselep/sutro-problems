"""Search archive joins that preserve each output's accumulated sum."""
from array import array
from functools import lru_cache
import heapq
from math import isqrt
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
FROZEN = ATTEMPTS.parent / "snapshots/snap_0196_adeae94f_479ce782/best_4x4.ir"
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
        self.quotient_ids = quotient_ids
        self.exact_ids = exact_ids
        self.representatives = array("I", [0, 1])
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
                        self.representatives.append(exact)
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

    @lru_cache(maxsize=64)
    def archived(self, n):
        prog = trace(self.files[n])
        return prog, interfaces(prog)

    def rebuild(self, edges):
        _, _, _, first, marker = edges[0]
        assert marker == -1
        prog, cuts = self.archived(first)
        lines = [",".join(map(str, prog[0]))]
        prior = cuts[0]
        layout = {a: a for a in CELLS}
        switches = []
        for _, _, _, n, step in edges[1:]:
            if n == -1:
                built, entries = prior
                group, x, y, dest = step
                sources = []
                kept = []
                required = [group * 8 + x, group * 8 + y]
                for tag, addr in entries:
                    code = abstract(tag)
                    if code in required:
                        required.remove(code)
                        sources.append((tag, addr))
                    else:
                        kept.append((tag, addr))
                assert not required and len(sources) == 2
                occupied = {addr for _, addr in kept}
                dst = next(addr for addr in CELLS if TIER[addr] == dest + 1 and addr not in occupied)
                result = value("add", [tag >> 3 for tag, _ in sources])
                lines.append("add " + ",".join(str(layout[a]) for a in (dst, *(a for _, a in sources))))
                kept.append((result * 8 + dest, dst))
                prior = built, sorted(kept)
                continue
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

