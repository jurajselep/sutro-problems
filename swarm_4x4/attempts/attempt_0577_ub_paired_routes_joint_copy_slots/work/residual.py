"""Test the same inverse seam using residual operands in concrete prefix memory."""
import argparse
from array import array
from bisect import insort
from collections import Counter
import json
from heapq import heappush, heapreplace
from hashlib import sha256
from io import StringIO

from subtraction import WORK, arc, control, emit
from paths import value


def state_key(codes):
    return array("H", codes).tobytes()


def prefix_states(program):
    inputs, ops, _ = program
    live_states = arc.interfaces(program, False)
    memory = {a: tag for tag, a in live_states[0][0]}
    assert len(memory) == len(inputs)
    cost = 0
    for cut, (live, _) in enumerate(live_states):
        by_code = {tag: addr for addr, tag in sorted(memory.items())}
        by_code.update(live)
        yield cut, live, by_code, cost
        if cut == len(ops):
            break
        op, dst, srcs = ops[cut]
        tag = value(op, [memory[addr] >> 3 for addr in srcs])
        memory[dst] = (tag << 3) + arc.TIER[dst] - 1
        cost += sum(arc.TIER[addr] for addr in srcs)


def local_pairs(live, by_code):
    # A suffix needs at least one live bridge operand in this bounded probe.
    # Enumerate both directions with one residual operand of the same output.
    mask = 15 << 3
    live_set = {tag for tag, _ in live}
    groups = {}
    for tag in live_set:
        if tag >> 3 > 32:
            groups.setdefault(tag & ~(mask | 7), []).append(tag)
    for t in by_code:
        if t >> 3 <= 32 or t in live_set:
            continue
        group = t & ~(mask | 7)
        tm = t & mask
        for s in groups.get(group, ()):
            sm = s & mask
            if sm == tm:
                continue
            base = group | (sm ^ tm)
            overlap = sm & tm
            if overlap == tm:
                yield s, t, base, True
            elif overlap == sm:
                yield t, s, base, False


class IRText(StringIO):
    def read_text(self):
        return self.getvalue()


def virtual_bridge(files, tail, witness):
    n, cut, live, sources, a, b, da, db, z, v = witness
    last, j = tail[0]
    tail_full = [(last, k) for k in range(-1, j)] + tail
    suffix = arc.trace(IRText(arc.rebuild(files, tail_full, False)))
    wanted = arc.interfaces(suffix, False)[j][0]
    post = dict((addr, tag) for tag, addr in live)
    x, y = (addr for _, addr in sources)
    for tag, addr, drop in ((a, x, da), (b, y, db)):
        if drop:
            post.pop(addr, None)
        else:
            post[addr] = tag
    virtual_dst = max(arc.CELLS) + 1
    post[virtual_dst] = z
    have = sorted((tag, addr) for addr, tag in post.items())
    assert [tag >> 3 for tag, _ in have] == [tag >> 3 for tag, _ in wanted]
    mapping = {dst: src for (_, src), (_, dst) in zip(have, wanted)}
    for addr in arc.CELLS:
        mapping.setdefault(addr, virtual_dst + addr)
    rows = (arc.ATTEMPTS / files[n]).read_text().splitlines()[:cut + 1]
    rows.append(f"sub {virtual_dst},{x},{y}")
    rows.extend(op + " " + ",".join(str(mapping[q]) for q in [dst, *srcs])
                for op, dst, srcs in suffix[1][j:])
    rows.append(",".join(str(mapping[q]) for q in suffix[2]))
    return "\n".join(rows) + "\n"


def polish(files, after, queues, requested):
    run = f"{len(files)}-{requested}"
    import sys
    sys.path.insert(0, str(next(WORK.parents[1].glob("attempt_0244*/work"))))
    from shear import certified_floor, ea

    seen = set()
    counts = Counter()
    best = 10**8
    menus = [sorted(heap, reverse=True) for heap in queues.values()]
    # Interleave subset-pair classes so one frequent cut does not crowd out the menu.
    for depth in range(max(map(len, menus), default=0)):
        for menu in menus:
            if depth >= len(menu):
                continue
            neg_score, _, witness = menu[depth]
            ir = virtual_bridge(files, arc.steps(witness[-1], after), witness)
            trace, _ = ea.parse_ir_to_ssa(ir)
            trace = ea.canonicalize_ssa(trace)
            trace = ea.SSAProgram(
                [ea.SSAOp(op.code, op.dest, tuple(sorted(op.srcs)))
                 if op.code in ("add", "mul") else op for op in trace.ops], trace.outputs)
            key = sha256(repr(trace).encode()).digest()
            if key in seen:
                continue
            seen.add(key)
            assert sum(op.code == "sub" for op in trace.ops) == 1
            ea.verify_and_score_ir(ir)
            numerator, denominator = certified_floor(trace)
            floor = -(-numerator // denominator)
            counts[f"floor {floor}"] += 1
            if floor < best:
                assignment, score, exact = ea.solve_tier_exact(trace, max_tier=8, time_limit=5)
                counts["exact solves" if exact else "unresolved solves"] += 1
                if assignment and score < best:
                    best = score
                    out = ea.emit_ir_from_ssa(trace, assignment)
                    assert ea.verify_and_score_ir(out) == score
                    (WORK / f"polished-{run}.ir").write_text(out)
                    print("polished minimum", best, "floor", floor, "proxy", -neg_score,
                          "prefix", witness[0], "cut", witness[1], flush=True)
            if len(seen) >= requested:
                break
        if len(seen) >= requested:
            break
    result = dict(tested=len(seen), minimum=best if best != 10**8 else None, counts=counts)
    (WORK / f"polish-{run}.json").write_text(json.dumps(result))
    print("polish", json.dumps(result), flush=True)


def scan(limit, requested):
    control()
    census = json.loads((arc.ARCHIVE / "census.json").read_text())
    files = [p for score, p in census if score <= 2000][:limit]
    ids, edges, skipped = arc.graph(files)
    reverse = [{} for _ in edges]
    for u, neighbors in enumerate(edges):
        for v, edge in neighbors.items():
            reverse[v][u] = edge
    right, after = arc.shortest(reverse, 1)
    del edges, reverse
    floors = {}
    sem_nodes = {}
    for key, v in ids.items():
        sem = arc.semantics(key)
        if right[v] < floors.get(sem, 10**8):
            floors[sem] = right[v]
            sem_nodes[sem] = v
    print("archive", len(files) - skipped, "suffix states", len(ids), flush=True)
    best = 10**8
    counts = Counter()
    queues = {}
    serial = 0
    witness = None
    for n, path in enumerate(files):
        try:
            prog = arc.trace(arc.ATTEMPTS / path)
            states = list(prefix_states(prog))
        except (KeyError, ValueError):
            continue
        counts["prefixes"] += 1
        for cut, live, by_code, prefix_cost in states:
            counts["cuts"] += 1
            codes = [tag for tag, _ in live]
            for a, b, zbase, a_live in local_pairs(live, by_code):
                counts["residual pairs"] += 1
                charge = (a & 7) + (b & 7) + 2
                resident = a if a_live else b
                stale = b if a_live else a
                for drop_resident in (False, True):
                    for keep_stale in (False, True):
                        target = codes.copy()
                        if drop_resident:
                            target.remove(resident)
                        if keep_stale:
                            insort(target, stale)
                        insort(target, zbase)
                        sem = arc.semantics(state_key(target))
                        if sem not in floors:
                            continue
                        counts["semantic matches"] += 1
                        if requested:
                            da, db = (drop_resident, not keep_stale) if a_live else (not keep_stale, drop_resident)
                            proxy = prefix_cost + charge + floors[sem]
                            # Separate by signed operand support and retention pattern.
                            group = (a >> 3, b >> 3, da, db)
                            heap = queues.setdefault(group, [])
                            if len(heap) < 24 or proxy < -heap[0][0]:
                                serial += 1
                                packed = (n, cut, live, [(a, by_code[a]), (b, by_code[b])],
                                          a, b, da, db, zbase, sem_nodes[sem])
                                item = (-proxy, -serial, packed)
                                if len(heap) < 24:
                                    heappush(heap, item)
                                else:
                                    heapreplace(heap, item)
                        target.remove(zbase)
                        for tier in range(8):
                            z = zbase + tier
                            moved = target.copy()
                            insort(moved, z)
                            v = ids.get(state_key(moved))
                            if v is None:
                                continue
                            counts["exact tier matches"] += 1
                            score = prefix_cost + charge + right[v]
                            if score <= 664:
                                counts["at or below cutoff"] += 1
                            if score < best:
                                best = score
                                da, db = (drop_resident, not keep_stale) if a_live else (not keep_stale, drop_resident)
                                witness = n, cut, live, [(a, by_code[a]), (b, by_code[b])], a, b, da, db, z, v
                                print("new minimum", best, "prefix", n, "cut", cut, flush=True)
        if (n+1) % 2000 == 0:
            print("scanned", n+1, dict(counts), flush=True)
    if witness:
        n, cut, live, sources, a, b, da, db, z, v = witness
        tail = arc.steps(v, after)
        last, j = tail[0]
        tail_full = [(last, k) for k in range(-1, j)] + tail
        suffix = arc.trace(IRText(arc.rebuild(files, tail_full, False)))
        prefix_path = arc.ATTEMPTS / files[n]
        ir = emit(prefix_path.read_text(), cut, live, sources, suffix, j,
                  a, b, da, db, z)
        assert arc.score_4x4(ir) == best
        (WORK / f"residual-{limit}.ir").write_text(ir)
    result = dict(limit=limit, skipped=skipped, suffix_states=len(ids), minimum=best if witness else None,
                  counts=counts, prefix=files[witness[0]] if witness else None, witness=witness)
    (WORK / f"residual-{limit}.json").write_text(json.dumps(result))
    print(json.dumps(result), flush=True)
    if requested:
        polish(files, after, queues, requested)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    parser.add_argument("--polish", type=int, default=0)
    args = parser.parse_args()
    scan(args.limit, args.polish)
