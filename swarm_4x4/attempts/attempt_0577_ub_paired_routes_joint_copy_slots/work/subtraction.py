"""Exhaustive single-SUB bridge search on the equal-tier archive graph."""
import argparse
from array import array
from bisect import insort
from collections import Counter, defaultdict
import json
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parents[1].glob("attempt_0555*/work"))))
import addition as arc

MASK = 15 << 3
DROP_OPTIONS = ((True, True), (True, False), (False, True), (False, False))


def pairs(codes):
    groups = defaultdict(set)
    for code in codes:
        if code >> 3 > 32:
            groups[((code >> 3) - 32) // 16].add(code)
    for group in groups.values():
        if len(group) < 2:
            continue
        for superset in sorted(group):
            for subset in sorted(group):
                s, t = superset & MASK, subset & MASK
                if s != t and s & t == t:
                    yield superset, subset, (superset & ~(MASK | 7)) | (s ^ t)


def physical(files, head, tail, a, b, drop_a, drop_b, result):
    first, i = head[-1]
    last, j = tail[0]
    head_full = head + [(first, k) for k in range(i + 1, len(arc.trace(arc.ATTEMPTS / files[first])[1]) + 1)]
    tail_full = [(last, k) for k in range(-1, j)] + tail
    prefix_ir = arc.rebuild(files, head_full, False)
    suffix_ir = arc.rebuild(files, tail_full, False)
    prefix_path, suffix_path = WORK / "prefix.ir", WORK / "suffix.ir"
    prefix_path.write_text(prefix_ir)
    suffix_path.write_text(suffix_ir)
    cut = len(head) - 1
    live = arc.interfaces(arc.trace(prefix_path), False)[cut][0]
    return emit(prefix_ir, cut, live, live, arc.trace(suffix_path), j,
                a, b, drop_a, drop_b, result)


def emit(prefix_ir, cut, live, sources, suffix, j, a, b, drop_a, drop_b, result):
    live = live.copy()
    wanted = arc.interfaces(suffix, False)[j][0]
    x = next(item for item in sources if item[0] == a)
    y = next(item for item in sources if item[0] == b)
    for drop, item in ((drop_a, x), (drop_b, y)):
        if drop and item in live:
            live.remove(item)
        if not drop and item not in live:
            live.append(item)
    held = {addr for _, addr in live}
    dst = next(addr for addr in arc.CELLS if addr not in held and arc.TIER[addr] == (result & 7) + 1)
    live.append((result, dst))
    live.sort()
    assert [t for t, _ in live] == [t for t, _ in wanted]
    mapping = {v: u for (_, u), (_, v) in zip(live, wanted)}
    used = set(mapping.values())
    for tier in range(1, 9):
        left = [addr for addr in arc.CELLS if addr not in used and arc.TIER[addr] == tier]
        right = [addr for addr in arc.CELLS if addr not in mapping and arc.TIER[addr] == tier]
        assert len(left) == len(right)
        mapping.update(zip(right, left))
    rows = prefix_ir.splitlines()[:cut + 1]
    rows.append(f"sub {dst},{x[1]},{y[1]}")
    for op, dest, sources in suffix[1][j:]:
        rows.append(op + " " + ",".join(str(mapping[q]) for q in [dest, *sources]))
    rows.append(",".join(str(mapping[q]) for q in suffix[2]))
    return "\n".join(rows) + "\n"


def control():
    # A synthetic pair of archive parents creates a known inverse seam. The
    # prefix computes X+T in an unused slot; the suffix consumes X and T.
    witness = arc.WORK / "addition-200.ir"
    rows = witness.read_text().splitlines()
    prog = arc.trace(witness)
    cuts = arc.interfaces(prog, False)
    for index, (op, dst, sources) in enumerate(prog[1]):
        if op != "add":
            continue
        live = dict((addr, code) for code, addr in cuts[index][0])
        x, t = (live[addr] for addr in sources)
        if (x & MASK) & (t & MASK):
            continue
        temp = next(addr for addr in arc.CELLS if addr not in live)
        # The inserted SUB restores the first source for the original ADD.
        p = rows[:index + 1] + [f"add {temp},{sources[0]},{sources[1]}",
                                f"sub {sources[0]},{temp},{sources[1]}"] + rows[index + 1:]
        ir = "\n".join(p) + "\n"
        s = ((x | t) & ~7) | (arc.TIER[temp] - 1)
        assert (s, t, x & ~7) in list(pairs([s, t]))
        score = arc.score_4x4(ir)
        charge = sum(arc.TIER[a] for a in (*sources, temp, sources[1]))
        assert score == arc.score_4x4(witness.read_text()) + charge
        (WORK / "inverse-control.ir").write_text(ir)
        print("inverse control", score, "charge", charge, "add index", index, flush=True)
        return
    raise AssertionError("inverse control unavailable")


def scan(limit):
    census = json.loads((arc.ARCHIVE / "census.json").read_text())
    files = [p for cost, p in census if cost <= 2000][:limit]
    ids, edges, skipped = arc.graph(files)
    reverse = [{} for _ in edges]
    for u, neighbors in enumerate(edges):
        for v, edge in neighbors.items():
            reverse[v][u] = edge
    left, before = arc.shortest(edges, 0)
    right, after = arc.shortest(reverse, 1)
    del edges, reverse
    control()
    floors = {}
    for key, v in ids.items():
        sem = arc.semantics(key)
        floors[sem] = min(floors.get(sem, 10**8), right[v])
    print("archive", len(files) - skipped, "states", len(ids), "free optimum", left[1], flush=True)
    best = 10**8
    witness = None
    counts = Counter()
    for key, u in ids.items():
        codes = array("H")
        codes.frombytes(key)
        for a, b, zbase in pairs(codes):
            counts["strict containment pairs"] += 1
            charge = (a & 7) + (b & 7) + 2
            prefix_cost = left[u] + charge
            for da, db in DROP_OPTIONS:
                target = list(codes)
                if da:
                    target.remove(a)
                if db:
                    target.remove(b)
                insort(target, zbase)
                sem = arc.semantics(array("H", target).tobytes())
                floor = floors.get(sem)
                if floor is None:
                    continue
                counts["semantic matches"] += 1
                target.remove(zbase)
                for tier in range(8):
                    z = zbase + tier
                    moved = target.copy()
                    insort(moved, z)
                    v = ids.get(array("H", moved).tobytes())
                    if v is None:
                        continue
                    counts["exact tier matches"] += 1
                    total = prefix_cost + right[v]
                    if total <= 664:
                        counts["at or below cutoff"] += 1
                    if total < best:
                        best = total
                        witness = u, v, a, b, da, db, z
                        print("new minimum", best, "bridge", witness[2:], flush=True)
    summary = dict(programs=len(files)-skipped, skipped=skipped, states=len(ids), free_optimum=left[1],
                   minimum_sub=best if witness else None, counts=counts)
    if witness:
        u, v, a, b, da, db, z = witness
        head, tail = arc.steps(u, before)[::-1], arc.steps(v, after)
        ir = physical(files, head, tail, a, b, da, db, z)
        assert arc.score_4x4(ir) == best
        (WORK / f"subtraction-{limit}.ir").write_text(ir)
        summary["bridge"] = witness
        summary["prefix"] = [(files[n], k) for n, k in head]
        summary["suffix"] = [(files[n], k) for n, k in tail]
    (WORK / f"summary-{limit}.json").write_text(json.dumps(summary))
    print(json.dumps({k: v for k, v in summary.items() if k not in ("prefix", "suffix")}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    scan(parser.parse_args().limit)
