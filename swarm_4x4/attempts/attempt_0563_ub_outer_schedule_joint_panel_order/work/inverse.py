"""One subtraction from a physical archive prefix into a shortest archive suffix."""
from array import array
from bisect import insort
from collections import Counter, defaultdict
from pathlib import Path
import argparse
import json
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parents[1].glob("attempt_0550_ub_archive_bridge_*/work"))))
from bridge import (ARCHIVE, ATTEMPTS, CELLS, TIER, graph, interfaces, rebuild,
                    score_4x4, semantics, shortest, steps, trace)
from splice import value


def key(codes):
    return array("H", codes).tobytes()


def reconstruct(files, after, prefix, cut, x, y, dst, live, target):
    tail = steps(target, after)
    first, start = tail[0]
    full = [(first, k) for k in range(-1, start)] + tail
    suffix = WORK / "suffix.ir"
    suffix.write_text(rebuild(files, full, False))
    program = trace(suffix)
    wanted = interfaces(program, False)[start][0]
    assert [t for t, _ in live] == [t for t, _ in wanted]
    layout = {old: new for (_, new), (_, old) in zip(live, wanted)}
    used = set(layout.values())
    for tier in range(1, 9):
        old = [a for a in CELLS if TIER[a] == tier and a not in layout]
        new = [a for a in CELLS if TIER[a] == tier and a not in used]
        layout.update(zip(old, new, strict=True))
    lines = prefix.read_text().splitlines()[:cut + 1]
    lines.append(f"sub {dst},{x},{y}")

    def remap(addresses):
        return ",".join(str(layout[a]) for a in addresses)

    for op, dest, sources in program[1][start:]:
        lines.append(op + " " + remap([dest, *sources]))
    lines.append(remap(program[2]))
    return "\n".join(lines) + "\n"


def run(limit, deep_only=False):
    run_id = f"{limit}-deep" if deep_only else str(limit)
    files = [p for s, p in json.loads((ARCHIVE / "census.json").read_text()) if s <= 2000][:limit]
    ids, edges, skipped = graph(files)
    reverse = [{} for _ in edges]
    for u, neighbors in enumerate(edges):
        for v, w in neighbors.items():
            reverse[v][u] = w
    remaining, after = shortest(reverse, 1)
    del edges, reverse
    floor = {}
    for seam, u in ids.items():
        semantic = semantics(seam)
        floor[semantic] = min(floor.get(semantic, 10**8), remaining[u])
    print(f"Indexed {len(ids)} suffix seams", flush=True)
    counts = Counter()
    best = 10**8
    best_stale = 10**8
    capacity = [2*t-1 for t in range(1, 9)]
    for n, filename in enumerate(files):
        prefix = ATTEMPTS / filename
        try:
            program = trace(prefix)
            states = interfaces(program, False)
        except (ValueError, KeyError):
            continue
        memory = {a: index for index, a in enumerate(program[0], 1)}
        children = {}
        prefix_cost = 0
        for cut, (live, _) in enumerate(states):
            occupied = {a for _, a in live}
            counts["cuts"] += 1
            values = defaultdict(list)
            for addr, tag in memory.items():
                if tag > 32:
                    values[(tag-32)//16].append((tag, addr))
            for xcode, x in live:
                tag = xcode >> 3
                mask = tag & 15
                if tag <= 32 or mask.bit_count() < 2:
                    continue
                for subtag, y in values[(tag-32)//16]:
                    submask = subtag & 15
                    if submask == mask or submask & mask != submask:
                        continue
                    direct = subtag in children[x]
                    counts["direct_child_pairs" if direct else "nonchild_pairs"] += 1
                    if deep_only and direct:
                        continue
                    is_stale = y not in occupied
                    counts["nested_pairs"] += 1
                    counts["stale_pairs"] += is_stale
                    total = prefix_cost + TIER[x] + TIER[y]
                    zbase = (tag ^ submask) << 3
                    ycode = (subtag << 3) + TIER[y] - 1
                    cap = max(best, best_stale) if is_stale else best
                    for keep_x, keep_y in ((True, True), (False, True), (True, False), (False, False)):
                        kept = [(code, a) for code, a in live
                                if (a != x or keep_x) and (a != y or keep_y)]
                        if is_stale and keep_y:
                            kept.append((ycode, y))
                            kept.sort()
                        stripped = [code & ~7 for code, _ in kept]
                        insort(stripped, zbase)
                        if total + floor.get(key(stripped), 10**8) >= cap:
                            continue
                        counts["semantic_lookups_passing_bound"] += 1
                        used = Counter(TIER[a] for _, a in kept)
                        codes = [code for code, _ in kept]
                        for tier in range(1, 9):
                            if used[tier] >= capacity[tier - 1]:
                                continue
                            z = zbase + tier - 1
                            query = codes.copy()
                            insort(query, z)
                            target = ids.get(key(query))
                            if target is None:
                                continue
                            counts["tier_matches_after_pruning"] += 1
                            cost = total + remaining[target]
                            if cost >= best and (not is_stale or cost >= best_stale):
                                continue
                            held = {a for _, a in kept}
                            dst = next(a for a in CELLS if TIER[a] == tier and a not in held)
                            moved = sorted(kept + [(z, dst)])
                            ir = reconstruct(files, after, prefix, cut, x, y, dst, moved, target)
                            assert score_4x4(ir) == cost
                            for scope, improve in [("all", cost < best),
                                                   ("stale", is_stale and cost < best_stale)]:
                                if improve:
                                    stem = WORK / f"inverse-{run_id}-{scope}"
                                    stem.with_suffix(".ir").write_text(ir)
                                    stem.with_suffix(".json").write_text(json.dumps(dict(
                                        cost=cost, prefix=filename, cut=cut, superset=mask,
                                        subset=submask, recovered=mask^submask, x=x, y=y,
                                        dst=dst, stale=is_stale, direct_child=direct,
                                        cell=(tag-32)//16, prefix_cost=prefix_cost,
                                        suffix_cost=remaining[target])))
                            best = min(best, cost)
                            if is_stale:
                                best_stale = min(best_stale, cost)
                            print(f"Matched {cost} at cut {cut} ({'stale' if is_stale else 'live'})", flush=True)
            if cut < len(program[1]):
                op, dst, sources = program[1][cut]
                operands = [memory[a] for a in sources]
                parent = children.get(sources[0], ()) if op == "copy" else ()
                children[dst] = tuple(operands) if op == "add" else parent
                memory[dst] = value(op, operands)
                prefix_cost += sum(TIER[a] for a in sources)
        if (n+1) % 1000 == 0:
            print(f"Scanned {n+1} prefixes", flush=True)
    summary = dict(programs=len(files)-skipped, seams=len(ids), **counts,
                   best=best if best < 10**8 else None,
                   best_stale=best_stale if best_stale < 10**8 else None)
    (WORK / f"result-{run_id}.json").write_text(json.dumps(summary) + "\n")
    print(json.dumps(summary), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=200)
    parser.add_argument("--deep-only", action="store_true")
    args = parser.parse_args()
    run(args.limit, args.deep_only)
