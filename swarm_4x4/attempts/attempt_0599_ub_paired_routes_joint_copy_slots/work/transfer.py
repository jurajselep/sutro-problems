"""Price a two-result accumulator transfer at archived schedule cuts."""
from array import array
from collections import Counter, defaultdict
from heapq import heappush, heapreplace
from io import StringIO
import json
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0555*/work"))))
import addition as arc
from paths import value


class TextIR(StringIO):
    def read_text(self):
        return self.getvalue()


def candidates(live, memory):
    by_output = defaultdict(list)
    for code, address in live:
        tag = code >> 3
        if tag > 32:
            by_output[tag & ~15].append((tag & 15, address))
    if all(len(group) < 2 for group in by_output.values()):
        return
    dead = memory.keys() - {address for _, address in live}
    for t_addr in sorted(dead):
        tag = memory[t_addr]
        group, t = tag & ~15, tag & 15
        if tag <= 32 or len(by_output.get(group, ())) < 2:
            continue
        for s, s_addr in by_output[group]:
            if t & s != t or t == s:
                continue
            for u, u_addr in by_output[group]:
                if s & u:
                    continue
                yield (s_addr, u_addr, t_addr), (group | (s ^ t), group | (u | t))


def placements(held, sources, tiers, order):
    """Return one physical placement for these tiers, if feasible."""
    s, u, t = sources
    second = u if order == 0 else s
    dst = []
    for index in (0, 1):
        blocked = held | ({second, t} if index == 0 else set()) | set(dst)
        tier = tiers[index ^ order]
        address = next((a for a in range((tier - 1)**2 + 1, tier**2 + 1)
                        if a not in blocked), None)
        if address is None:
            return None
        dst.append(address)
    return dst


def emit(prefix, cut, resident, sources, tags, order, suffix, j, tiers=None):
    suffix_live = arc.interfaces(suffix, False)[j][0]
    s, u, t = sources
    held = {address for _, address in resident}
    if tiers is None:
        dst = [65, 66]
    else:
        dst = placements(held, sources, tiers, order)
        assert dst
    ops = [("sub", s), ("add", u)]
    code = lambda tag, addr: tag if tiers is None else (tag << 3) + arc.TIER[addr] - 1
    post = sorted([(tag >> 3 if tiers is None else tag, addr) for tag, addr in resident]
                  + [(code(tags[i ^ order], a), a) for i, a in enumerate(dst)])
    wanted = [(tag >> 3 if tiers is None else tag, addr) for tag, addr in suffix_live]
    assert [z for z, _ in post] == [z for z, _ in wanted]
    mapping = {a: b for (_, a), (_, b) in zip(wanted, post)}
    for a in arc.CELLS:
        if a in mapping:
            continue
        if tiers is None:
            mapping[a] = 66 + a
        else:
            mapping[a] = next(b for b in arc.CELLS
                              if arc.TIER[b] == arc.TIER[a] and b not in mapping.values())
    rows = prefix.splitlines()[:cut + 1]
    for i, address in enumerate(dst):
        op, src = ops[i ^ order]
        rows.append(f"{op} {address},{src},{t}")
    for op, dest, srcs in suffix[1][j:]:
        rows.append(op + " " + ",".join(str(mapping[a]) for a in [dest, *srcs]))
    rows.append(",".join(str(mapping[a]) for a in suffix[2]))
    return "\n".join(rows) + "\n"


def run(limit, polish_count):
    files = [p for score, p in json.loads((arc.ARCHIVE / "census.json").read_text())
             if score <= 2000][:limit]
    ids, edges, skipped = arc.graph(files)
    reverse = [{} for _ in edges]
    for a, neighbors in enumerate(edges):
        for b, edge in neighbors.items():
            reverse[b][a] = edge
    right, after = arc.shortest(reverse, 1)
    del reverse, edges
    semantic = defaultdict(list)
    for key, node in ids.items():
        semantic[arc.semantics(key)].append((key, node))
    counts = Counter()
    best = float("inf")
    queue = []
    serial = 0
    frozen = arc.score_4x4((WORK / "frozen.ir").read_text())
    print("control", frozen, "files", len(files), "skipped", skipped, "tier states", len(ids), flush=True)

    def materialize(witness, tiers):
        n, cut, resident, sources, tags, order, node = witness
        tail = arc.steps(node, after)
        parent, j = tail[0]
        suffix_ir = arc.rebuild(files, [(parent, k) for k in range(-1, j)] + tail, False)
        suffix = arc.trace(TextIR(suffix_ir))
        return emit((ATTEMPTS / files[n]).read_text(), cut, resident,
                    sources, tags, order, suffix, j, tiers)

    for n, path in enumerate(files):
        try:
            program = arc.trace(ATTEMPTS / path)
            states = arc.interfaces(program, False)
        except (KeyError, ValueError):
            continue
        counts["programs"] += 1
        memory = {a: i for i, a in enumerate(program[0], 1)}
        prefix_cost = 0
        for cut, (live, _) in enumerate(states):
            counts["cuts"] += 1
            for sources, tags in candidates(live, memory):
                counts["eligible triples"] += 1
                s, u, t = sources
                resident = [(z, a) for z, a in live if a not in (s, u)]
                base = [code for code, _ in resident]
                semantic_key = arc.semantics(array("H", sorted(base + [z << 3 for z in tags])).tobytes())
                targets = semantic.get(semantic_key)
                if targets is None:
                    continue
                counts["semantic matches"] += 1
                charge = arc.TIER[s] + arc.TIER[u] + 2 * arc.TIER[t]
                paid = prefix_cost + charge
                node = min((node for _, node in targets), key=right.__getitem__)
                for order in (0, 1):
                    witness = (n, cut, resident, sources, tags, order, node)
                    item = (-(paid + right[node]), -serial, witness)
                    serial += 1
                    if len(queue) < polish_count:
                        heappush(queue, item)
                    elif queue and item > queue[0]:
                        heapreplace(queue, item)
                for key, node in targets:
                    leftover = list(array("H", key))
                    for z in base:
                        if z not in leftover:
                            break
                        leftover.remove(z)
                    else:
                        if [z >> 3 for z in leftover] != sorted(tags):
                            continue
                        tiers = tuple(next((z & 7) + 1 for z in leftover if z >> 3 == tag)
                                      for tag in tags)
                        held = {a for _, a in resident}
                        for order in (0, 1):
                            placed = placements(held, sources, tiers, order)
                            if not placed:
                                counts[f"blocked order {order}"] += 1
                                continue
                            counts[f"physical order {order}"] += 1
                            counts[f"last result overwrites T order {order}"] += placed[1] == t
                            score = paid + right[node]
                            counts["physical at most 664"] += score <= 664
                            if score < best:
                                witness = (n, cut, resident, sources, tags, order, node)
                                ir = materialize(witness, tiers)
                                assert arc.score_4x4(ir) == score
                                best = score
                                (WORK / f"transfer-{limit}.ir").write_text(ir)
                                print("new physical minimum", score, "prefix", path,
                                      "cut", cut, "sources", sources, "tags", tags,
                                      "order", order, "tiers", tiers, flush=True)
            if cut < len(program[1]):
                op, dst, srcs = program[1][cut]
                memory[dst] = value(op, [memory[a] for a in srcs])
                prefix_cost += sum(arc.TIER[a] for a in srcs)
        if (n + 1) % 2000 == 0:
            print("scanned", n + 1, dict(counts), flush=True)
    result = dict(counts=counts, tier_min=best if best != float("inf") else None)
    print("scan", json.dumps(result), flush=True)
    (WORK / f"transfer-{limit}.json").write_text(json.dumps(result))
    if queue:
        polish(limit, [(materialize(w, None), w) for _, _, w in sorted(queue, reverse=True)])


def polish(limit, menu):
    sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0244*/work"))))
    from shear import certified_floor, ea

    seen = set()
    floors = Counter()
    best = float("inf")
    for ir, witness in menu:
        program, _ = ea.parse_ir_to_ssa(ir)
        trace = ea.canonicalize_ssa(program)
        key = repr(trace)
        if key in seen:
            continue
        seen.add(key)
        arc.score_4x4(ir)
        n, d = certified_floor(trace)
        floor = -(-n // d)
        floors[floor] += 1
        if floor >= best:
            continue
        assignment, score, exact = ea.solve_tier_exact(trace, max_tier=8, time_limit=5)
        if assignment and score < best:
            out = ea.emit_ir_from_ssa(trace, assignment)
            assert arc.score_4x4(out) == score
            (WORK / f"transfer-polished-{limit}.ir").write_text(out)
            print("recolored", score, "integer floor", floor, "solver exact", exact,
                  "prefix index", witness[0], "cut", witness[1], "order", witness[-2], flush=True)
            best = score
    print("polish", len(seen), "floors", dict(sorted(floors.items())), "best", best, flush=True)


if __name__ == "__main__":
    run(*map(int, sys.argv[1:]))
