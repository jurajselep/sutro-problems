"""Transport a suffix along a tensor automorphism and reconnect by polynomial tags."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
sys.path.insert(0, str(next(SWARM.glob("attempts/attempt_0075*/work"))))
import exact_alloc as ea

IDENTITY = tuple(range(4))


def maps(full):
    if full:
        axes = tuple(permutations(IDENTITY))
        yield from product(axes, axes, axes, (False, True))
    else:
        for axis in range(3):
            for a, b in combinations(IDENTITY, 2):
                swap = list(IDENTITY)
                swap[a], swap[b] = swap[b], swap[a]
                maps = [IDENTITY] * 3
                maps[axis] = tuple(swap)
                yield (*maps, False)
        yield IDENTITY, IDENTITY, IDENTITY, True


def transform(tag, symmetry):
    rows, cols, inner, transpose = symmetry
    kind, a, b = tag
    if kind == "A":
        return ("B", inner[b], rows[a]) if transpose else ("A", rows[a], inner[b])
    if kind == "B":
        return ("A", cols[b], inner[a]) if transpose else ("B", inner[a], cols[b])
    row, col = rows[a // 4], cols[a % 4]
    if transpose:
        row, col = col, row
    return "C", 4 * row + col, sum(1 << inner[k] for k in IDENTITY if b >> k & 1)


def key(pg):
    return tuple((op.code, tuple(sorted(op.srcs))) for op in pg.ops), pg.outputs


def allocation_key(pg):
    end = [1] * 32 + list(range(1, len(pg.ops) + 1))
    reads = [0] * len(end)
    for step, op in enumerate(pg.ops, 1):
        for src in op.srcs:
            end[src] = step
            reads[src] += 1
    for value in pg.outputs:
        end[value] = len(pg.ops) + 1
        reads[value] += 1
    return tuple(sorted(zip(end[:32], reads[:32]))) + tuple(zip(end[32:], reads[32:]))


def cut_counts(pg):
    counts = [0]
    for op in pg.ops:
        counts.append(counts[-1] + (op.code != "copy"))
    return counts


def splices(pg, full, route, dedup_alloc=False, tail_pg=None, min_cut=1):
    tags = ea.decompile_semantics(pg)
    paired = tail_pg is not None
    tail_pg = tail_pg if paired else pg
    tail_tags = ea.decompile_semantics(tail_pg)
    outputs = [tags[v] for v in pg.outputs]
    tail_outputs = [tail_tags[v] for v in tail_pg.outputs]
    transports = list(maps(full))
    if paired and not full:
        transports.insert(0, (IDENTITY, IDENTITY, IDENTITY, False))
    all_tags = set(tail_tags.values())
    images = [(s, {tag: transform(tag, s) for tag in all_tags}) for s in transports]
    prefix = defaultdict(list)
    for v in range(32):
        prefix[tags[v]].append(v)
    suffix_sources = set(tail_pg.outputs)
    interfaces = [None] * len(tail_pg.ops)
    for cut in reversed(range(1, len(tail_pg.ops))):
        op = tail_pg.ops[cut]
        suffix_sources.discard(op.dest)
        suffix_sources.update(op.srcs)
        interfaces[cut] = tuple(sorted(suffix_sources))
    tail_cuts = defaultdict(list)
    for cut, count in enumerate(cut_counts(tail_pg)[1:-1], 1):
        tail_cuts[count].append(cut)
    signature_of = allocation_key if dedup_alloc else key
    seen = {signature_of(pg), signature_of(tail_pg)}
    counts = cut_counts(pg)
    for cut, op in enumerate(pg.ops[:-1], 1):
        prefix[tags[op.dest]].append(op.dest)
        if cut < min_cut:
            continue
        matching_cuts = tail_cuts[counts[cut]] if paired else [cut]
        for tail_cut in matching_cuts:
            boundary = interfaces[tail_cut]
            quadratic = {tail_tags[v] for v in boundary if tail_tags[v][0] == "C"}
            for symmetry, image in images:
                if any(image[tag] not in prefix for tag in quadratic):
                    continue
                choices = []
                for v in boundary:
                    old = tail_tags[v]
                    new = image[old]
                    available = prefix[new]
                    if not paired and old == new and route != "all-recent":
                        choices.append((v,))
                    elif route == "enumerate":
                        choices.append(tuple(available))
                    else:
                        choices.append((available[0 if route == "home" else -1],))
                offset = cut - tail_cut
                for sources in product(*choices):
                    remap = dict(zip(boundary, sources))
                    tail = [
                        ea.SSAOp(op.code, op.dest + offset,
                                 tuple(remap.get(v, v + offset) for v in op.srcs))
                        for op in tail_pg.ops[tail_cut:]
                    ]
                    transported_outputs = {
                        image[tag]: remap.get(v, v + offset)
                        for tag, v in zip(tail_outputs, tail_pg.outputs)
                    }
                    joined = ea.canonicalize_ssa(ea.SSAProgram(
                        pg.ops[:cut] + tail, tuple(transported_outputs[tag] for tag in outputs)
                    ))
                    signature = signature_of(joined)
                    if signature not in seen:
                        seen.add(signature)
                        yield (cut, tail_cut) if paired else cut, symmetry, joined


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--anchor", type=Path, default=WORK / "control.ir")
    parser.add_argument("--tail", type=Path)
    parser.add_argument("--out", type=Path, default=WORK / "pilot.ir")
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--route", choices=["recent", "home", "all-recent", "enumerate"], default="recent")
    parser.add_argument("--timeout", type=float, default=2)
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--dedup-alloc", action="store_true")
    args = parser.parse_args()
    pg, _ = ea.parse_ir_to_ssa(args.anchor.read_text())
    tail_pg = ea.parse_ir_to_ssa(args.tail.read_text())[0] if args.tail else None
    scores = Counter()
    best = (10**9, 10**9)
    for cut, symmetry, trial in splices(pg, args.full, args.route, args.dedup_alloc, tail_pg):
        assert ea.verify_classical_ssa(trial)
        if args.list:
            scores[cut] += 1
            continue
        _, birth, end, _, _, peak = ea.extract_liveness_and_cliques(trial)
        span = sum(e - b for b, e in zip(birth, end))
        tiers = (peak + 2) // 2
        ea.TIER_CAPS_8 = tuple(2 * t - 1 for t in range(1, tiers + 1))
        assignment, cost, exact = ea.solve_tier_exact(
            trial, max_tier=tiers, time_limit=args.timeout
        )
        scores[cost, exact] += 1
        print(f"cut={cut} symmetry={symmetry} ops={len(trial.ops)} span={span} cost={cost} exact={exact}", flush=True)
        if (cost, span) < best and assignment:
            ir = ea.emit_ir_from_ssa(trial, assignment)
            assert ea.verify_and_score_ir(ir) == cost
            args.out.write_text(ir)
            best = cost, span
    print("summary", sorted(scores.items()), flush=True)


if __name__ == "__main__":
    main()
