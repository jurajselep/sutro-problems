"""Apply the same crossing test to other low-cost ADD joins."""
import argparse
from array import array
from bisect import insort
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys

from commute import ARCHIVE, WORK, certified_floor, ea, orderings, semantic_steps

sys.path.insert(0, str(ARCHIVE))
import addition as arc


def payable_adds(ids, left, right, cap, counts):
    floor = {}
    for key, v in ids.items():
        if right[v] <= cap:
            s = arc.semantics(key)
            floor[s] = min(floor.get(s, cap+1), right[v])
    for key, u in ids.items():
        if left[u]+2 > cap:
            continue
        codes = array("H")
        codes.frombytes(key)
        by_output = defaultdict(set)
        for code in codes:
            tag = code >> 3
            if tag > 32:
                by_output[(tag-32)//16].add(code)
        for values in by_output.values():
            for a, b in combinations(sorted(values), 2):
                if a & b & (15 << 3):
                    continue
                charge = (a & 7) + (b & 7) + 2
                prefix = left[u] + charge
                if prefix > cap:
                    continue
                union = (a | b) & ~7
                for drop_a, drop_b in ((True, True), (True, False), (False, True), (False, False)):
                    target = list(codes)
                    if drop_a:
                        target.remove(a)
                    if drop_b:
                        target.remove(b)
                    insort(target, union)
                    if prefix + floor.get(arc.semantics(array("H", target).tobytes()), cap+1) > cap:
                        continue
                    target.remove(union)
                    for tier in range(8):
                        z = union + tier
                        moved = list(target)
                        insort(moved, z)
                        v = ids.get(array("H", moved).tobytes())
                        if v is not None and prefix + right[v] <= cap:
                            counts["payable joins"] += 1
                            yield u, v, a, b, drop_a, drop_b, z, prefix+right[v]


def scan(limit, cap, radius, max_traces):
    files = [p for s, p in json.loads((arc.ARCHIVE/"census.json").read_text()) if s <= 2000][:limit]
    ids, edges, skipped = arc.graph(files)
    reverse = [{} for _ in edges]
    for u, neighbors in enumerate(edges):
        for v, data in neighbors.items():
            reverse[v][u] = data
    left, before = arc.shortest(edges, 0)
    right, after = arc.shortest(reverse, 1)
    del edges, reverse
    print("indexed", len(files)-skipped, "programs", len(ids), "seams", flush=True)
    arc.WORK = WORK / "scan"
    arc.WORK.mkdir(exist_ok=True)
    counts = Counter()
    joins = set()
    seen = set()
    best_floor = 10**9
    best_score = 10**9
    for u, v, a, b, da, db, z, base_cost in payable_adds(ids, left, right, cap, counts):
        head = arc.steps(u, before)[::-1]
        tail = arc.steps(v, after)
        ir = arc.physical(files, head, tail, a, b, da, db, z)
        program, _ = ea.parse_ir_to_ssa(ir)
        seam = len(head)-1
        join_key = sha256(repr((program, seam)).encode()).digest()
        if join_key in joins:
            continue
        joins.add(join_key)
        assert ea.verify_and_score_ir(ir) == base_cost
        assert program.ops[seam].code == "add"
        for diamond in (False, True):
            for _, neighbor, move, ops in orderings(program, seam, radius, True, diamond):
                trace = ea.canonicalize_ssa(ea.SSAProgram(ops, program.outputs))
                key = sha256(repr(trace).encode()).digest()
                if key in seen:
                    continue
                if len(seen) == max_traces:
                    counts["trace cap hit"] += 1
                    break
                seen.add(key)
                num, denom = certified_floor(trace)
                floor = -(-num // denom)
                best_floor = min(best_floor, floor)
                counts[f"bound {floor}"] += 1
                if floor <= min(best_score, 670):
                    assignment, score, exact = ea.solve_tier_exact(trace, max_tier=8, time_limit=5)
                    counts["optimal" if exact else "MILP unresolved"] += 1
                    if assignment is not None and score < best_score:
                        best_score = score
                        out = ea.emit_ir_from_ssa(trace, assignment)
                        assert ea.verify_and_score_ir(out) == score
                        (WORK / f"scan-best-{limit}.ir").write_text(out)
                        (WORK / f"scan-source-{limit}.ir").write_text(ir)
                        print("new best", score, "bound", floor, "seam", seam, "neighbor",
                              neighbor, move, semantic_steps(program)[seam], flush=True)
                        if score < 665:
                            candidate = WORK.parent / "candidate/best_4x4.ir"
                            if score < ea.verify_and_score_ir(candidate.read_text()):
                                candidate.write_text(out)
            if counts["trace cap hit"]:
                break
        if counts["trace cap hit"]:
            break
    print("distinct joins", len(joins), "trace count", len(seen), "best floor", best_floor,
          "best witness", best_score, "counts", sorted(counts.items()), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=1000)
    parser.add_argument("--cap", type=int, default=665)
    parser.add_argument("--radius", type=int, default=5)
    parser.add_argument("--max-traces", type=int, default=2500)
    args = parser.parse_args()
    scan(args.limit, args.cap, args.radius, args.max_traces)
