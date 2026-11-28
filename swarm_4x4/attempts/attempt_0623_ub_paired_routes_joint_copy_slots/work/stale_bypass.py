"""Search archive cuts for direct complements and stale ADD donors."""
from array import array
from bisect import insort
from collections import Counter, defaultdict
from functools import lru_cache
from heapq import heappush, heapreplace
from io import StringIO
import json
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0550_ub_archive_bridge_*/work"))))
import bridge as archive
from paths import value


class TextIR(StringIO):
    def read_text(self):
        return self.getvalue()


def key(codes):
    return array("H", codes).tobytes()


def options(live, memory):
    groups = defaultdict(list)
    occupied = {address for _, address in live}
    for code, address in live:
        tag = code >> 3
        if tag > 32:
            groups[tag & ~15].append((tag & 15, address))
    for donor, tag in memory.items():
        group, mask = tag & ~15, tag & 15
        partials = groups.get(group, ())
        if tag <= 32 or donor in occupied or len(partials) < 2:
            continue
        for receiver_mask, receiver in partials:
            if receiver_mask & mask:
                continue
            union = receiver_mask | mask
            complement = next((address for subset, address in partials if not subset & union), None)
            if complement is None:
                continue
            yield donor, receiver, complement, (group | union) << 3


def producer_bypasses(live, latest, last_read, provenance):
    occupied = {address for _, address in live}
    for code, accumulator in live:
        if code >> 3 <= 32:
            continue
        producer = latest[accumulator]
        if producer not in provenance or last_read.get(accumulator, -1) >= producer:
            continue
        first, second = provenance[producer]
        held = occupied - {accumulator}
        for (donor, t, t_def), (complement, p, p_def) in ((first, second), (second, first)):
            if donor in held or complement in held:
                continue
            if donor != accumulator and latest[donor] != t_def:
                continue
            if complement != accumulator and latest[complement] != p_def:
                continue
            for receiver_code, receiver in live:
                u = receiver_code >> 3
                if u <= 32 or u & ~15 != p & ~15 or u & (p | t) & 15:
                    continue
                kept = [(entry, address) for entry, address in live
                        if address not in (accumulator, receiver)]
                insort(kept, ((p << 3) + archive.TIER[complement] - 1, complement))
                yield donor, receiver, complement, (u | t) << 3, kept, producer


def emit(prefix, cut, kept, donor, receiver, result, suffix, suffix_cut, tier, delete):
    right = archive.interfaces(suffix, False)[suffix_cut][0]
    occupied = {address for _, address in kept}
    if tier is None:
        dst = 65
    else:
        dst = next(address for address in archive.CELLS
                   if archive.TIER[address] == tier and address not in occupied)
    left = kept + [(result + (tier - 1 if tier else 0), dst)]
    if tier is None:
        left = [(code & ~7, address) for code, address in left]
        right = [(code & ~7, address) for code, address in right]
    left.sort()
    right.sort()
    assert [code for code, _ in left] == [code for code, _ in right]
    rename = {after: before for (_, before), (_, after) in zip(left, right)}
    used = set(rename.values())
    if tier is None:
        rename.update({a: a + 65 for a in archive.CELLS if a not in rename})
    else:
        for t in range(1, 9):
            addresses = [a for a in archive.CELLS if archive.TIER[a] == t]
            rename.update(zip((a for a in addresses if a not in rename),
                              (a for a in addresses if a not in used), strict=True))
    rows = prefix.splitlines()[:cut + 1]
    if delete is not None:
        del rows[delete + 1]
    rows.append(f"add {dst},{receiver},{donor}")
    for op, dest, sources in suffix[1][suffix_cut:]:
        rows.append(op + " " + ",".join(str(rename[a]) for a in (dest, *sources)))
    rows.append(",".join(str(rename[a]) for a in suffix[2]))
    return "\n".join(rows) + "\n"


def scan(limit, shortlist, mode):
    census = json.loads((archive.ARCHIVE / "census.json").read_text())
    files = [path for score, path in census if score <= 2000][:limit]
    ids, edges, skipped = archive.graph(files)
    reverse = [{} for _ in edges]
    for start, neighbors in enumerate(edges):
        for end, edge in neighbors.items():
            reverse[end][start] = edge
    cost, after = archive.shortest(reverse, 1)
    del edges, reverse
    best_target = {}
    for exact, node in ids.items():
        semantic = archive.semantics(exact)
        old = best_target.get(semantic)
        if old is None or cost[node] < cost[old]:
            best_target[semantic] = node
    print("indexed", len(files) - skipped, "programs", len(ids), "tier states", flush=True)

    @lru_cache(maxsize=64)
    def suffix_at(node):
        tail = archive.steps(node, after)
        source, cut = tail[0]
        full = archive.rebuild(files, [(source, k) for k in range(-1, cut)] + tail, False)
        return archive.trace(TextIR(full)), cut

    def materialize(witness, tier):
        n, cut, kept, donor, receiver, complement, result, delete, target = witness
        tail, tail_cut = suffix_at(target)
        prefix = (ATTEMPTS / files[n]).read_text()
        return emit(prefix, cut, kept, donor, receiver, result, tail, tail_cut, tier, delete)

    counts, queue = Counter(), []
    best = float("inf")
    serial = 0
    for n, path in enumerate(files):
        try:
            program = archive.trace(ATTEMPTS / path)
            states = archive.interfaces(program, False)
        except (KeyError, ValueError):
            continue
        counts["programs"] += 1
        memory = {a: i for i, a in enumerate(program[0], 1)}
        latest = {address: -1 for address in memory}
        last_read, provenance = {}, {}
        paid = 0
        for cut, (live, _) in enumerate(states):
            counts["cuts"] += 1
            if mode == "producer":
                trials = producer_bypasses(live, latest, last_read, provenance)
            else:
                trials = ((donor, receiver, complement, result,
                           [(code, address) for code, address in live if address != receiver], None)
                          for donor, receiver, complement, result in options(live, memory))
            for donor, receiver, complement, result, kept, delete in trials:
                counts["eligible"] += 1
                codes = [code for code, _ in kept]
                insort(codes, result)
                target = best_target.get(archive.semantics(key(codes)))
                if target is None:
                    continue
                counts["semantic"] += 1
                charge = paid + archive.TIER[donor] + archive.TIER[receiver]
                if delete is not None:
                    charge -= sum(archive.TIER[a] for a in program[1][delete][2])
                witness = (n, cut, kept, donor, receiver, complement, result, delete, target)
                item = (-(charge + cost[target]), -serial, witness)
                serial += 1
                if len(queue) < shortlist:
                    heappush(queue, item)
                elif queue and item > queue[0]:
                    heapreplace(queue, item)
                codes.remove(result)
                for tier in range(1, 9):
                    post = codes.copy()
                    insort(post, result + tier - 1)
                    target = ids.get(key(post))
                    if target is None:
                        continue
                    counts["physical"] += 1
                    score = charge + cost[target]
                    counts["physical <= 664"] += score <= 664
                    if score < best:
                        physical = (*witness[:-1], target)
                        ir = materialize(physical, tier)
                        assert archive.score_4x4(ir) == score
                        (WORK / f"physical-{mode}-{limit}.ir").write_text(ir)
                        print("physical best", score, path, "cut", cut,
                              "donor receiver complement", (donor, receiver, complement),
                              "result tier", tier, "deleted instruction", delete, flush=True)
                        best = score
            if cut < len(program[1]):
                op, dst, sources = program[1][cut]
                if op == "add":
                    provenance[cut] = tuple((a, memory[a], latest[a]) for a in sources)
                memory[dst] = value(op, [memory[a] for a in sources])
                for source in sources:
                    last_read[source] = cut
                latest[dst] = cut
                paid += sum(archive.TIER[a] for a in sources)
        if (n + 1) % 2000 == 0:
            print("scanned", n + 1, dict(counts), flush=True)
    summary = dict(counts=counts, physical_best=best if best != float("inf") else None)
    print(json.dumps(summary), flush=True)
    (WORK / f"scan-{mode}-{limit}.json").write_text(json.dumps(summary) + "\n")
    menu = [materialize(witness, None) for _, _, witness in sorted(queue, reverse=True)]
    if summary["physical_best"] is not None:
        menu.append((WORK / f"physical-{mode}-{limit}.ir").read_text())
    polish(menu, f"{mode}-{limit}")


def polish(menu, limit):
    sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0244*/work"))))
    from shear import certified_floor, ea

    best = float("inf")
    seen, floors = set(), Counter()
    for ir in [(WORK / "direct.ir").read_text(), *menu]:
        assert archive.score_4x4(ir) > 0
        program, _ = ea.parse_ir_to_ssa(ir)
        program = ea.canonicalize_ssa(program)
        signature = repr(program)
        if signature in seen:
            continue
        seen.add(signature)
        numerator, denominator = certified_floor(program)
        lower = -(-numerator // denominator)
        floors[lower] += 1
        if lower >= best:
            continue
        assignment, score, optimal = ea.solve_tier_exact(program, max_tier=8, time_limit=4)
        if assignment and score < best:
            result = ea.emit_ir_from_ssa(program, assignment)
            assert archive.score_4x4(result) == score
            (WORK / f"polished-{limit}.ir").write_text(result)
            best = score
            print("polished best", best, "lower", lower, "optimal", optimal, flush=True)
    print("polish exact floors", dict(sorted(floors.items())), "best", best, flush=True)


if __name__ == "__main__":
    limit, shortlist = map(int, sys.argv[1:3])
    scan(limit, shortlist, sys.argv[3] if len(sys.argv) > 3 else "literal")
