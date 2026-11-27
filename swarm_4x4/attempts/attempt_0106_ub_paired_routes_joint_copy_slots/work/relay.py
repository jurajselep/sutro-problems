"""Replace an input's entire replica tree with a two-hop chain."""
from collections import Counter
from itertools import product
from pathlib import Path
import argparse
import random
import sys

HERE = Path(__file__).resolve().parent
ATTEMPTS = HERE.parent.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0009*/work"))))
import exact_alloc as ea


def input_routes(program):
    roots = {i: i for i in range(32)}
    copies, uses = [[] for _ in range(32)], [[] for _ in range(32)]
    for pos, op in enumerate(program.ops):
        if op.code == "copy" and op.srcs[0] in roots:
            root = roots[op.srcs[0]]
            roots[op.dest] = root
            copies[root].append(pos)
        else:
            for arg, src in enumerate(op.srcs):
                if src in roots:
                    uses[roots[src]].append((pos, arg))
    return roots, copies, uses


def trace(program, roots, copies, uses, root, first, second, partition):
    relay = 32 + len(program.ops)
    final = relay + 1
    nodes = (root, relay, final)
    rewrites = dict(zip(uses[root], (nodes[p] for p in partition)))
    skipped = set(copies[root])
    ops = []
    for pos, op in enumerate(program.ops):
        if pos == first:
            ops.append(ea.SSAOp("copy", relay, (root,)))
        if pos == second:
            ops.append(ea.SSAOp("copy", final, (relay,)))
        if pos in skipped:
            continue
        sources = tuple(rewrites.get((pos, arg), src) for arg, src in enumerate(op.srcs))
        assert all(roots.get(src) != root or src == root for src in sources)
        ops.append(ea.SSAOp(op.code, op.dest, sources))
    return ea.canonicalize_ssa(ea.SSAProgram(ops, program.outputs))


def proposals(copies, uses, span, min_late, overlap, all_nodes, separated, roots):
    for root, group in enumerate(uses):
        if roots and root not in roots:
            continue
        reads = [pos for pos, _ in group]
        assert len(reads) == 4
        for partition in product(range(3), repeat=4):
            if not all(i in partition for i in (range(3) if all_nodes else (1, 2))):
                continue
            if partition.count(2) < min_late or partition[-1] != 2:
                continue
            if (tuple(sorted(partition)) != partition) != overlap:
                continue
            first_use = min(p for p, v in zip(reads, partition) if v != 0)
            second_use = min(p for p, v in zip(reads, partition) if v == 2)
            first_slots = set(range(max(0, first_use-span), first_use+1))
            second_slots = set(range(max(0, second_use-span), second_use+1))
            first_slots.update(p for p in copies[root] if p <= first_use)
            second_slots.update(p for p in copies[root] if p <= second_use)
            for i, j in product(sorted(first_slots), sorted(second_slots)):
                if i < j or (i == j and not separated):
                    yield root, i, j, partition


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("seed_ir", type=Path)
    parser.add_argument("label")
    parser.add_argument("--limit", type=int, default=100)
    parser.add_argument("--span", type=int, default=2)
    parser.add_argument("--late", type=int, default=2)
    parser.add_argument("--overlap", action="store_true")
    parser.add_argument("--all-nodes", action="store_true")
    parser.add_argument("--separated", action="store_true")
    parser.add_argument("--roots", nargs="+", type=int)
    parser.add_argument("--seed", type=int, default=106)
    args = parser.parse_args()
    program, _ = ea.parse_ir_to_ssa(args.seed_ir.read_text())
    roots, copies, uses = input_routes(program)
    moves = list(proposals(copies, uses, args.span, args.late, args.overlap, args.all_nodes, args.separated, args.roots))
    random.Random(args.seed).shuffle(moves)
    print("menu", len(moves), flush=True)
    best = 10000
    quality = ()
    counts = Counter()
    for move in moves[:args.limit]:
        routed = trace(program, roots, copies, uses, *move)
        physical, score, exact = ea.solve_tier_exact(routed, cutoff=min(best + 1, 671))
        counts["optimal" if exact and physical else "feasible" if physical else
               "unresolved" if score >= 10**9 else "cutoff"] += 1
        if physical:
            r, first, second, partition = move
            _, slots, _ = input_routes(routed)
            v = [r] + [routed.ops[pos].dest for pos in slots[r]]
            addresses = [physical[i] for i in v]
            tiers = [ea.addr_cost(a) for a in addresses]
            arith_gap = sum(o.code != "copy" for o in program.ops[first:second])
            distinct = len(set(tiers))
            rank = (distinct, len(set(partition)), arith_gap > 0,
                    tiers[0] > tiers[1] > tiers[2], partition.count(2), arith_gap)
            counts[f"score{score}"] += 1
            if score < best or (score == best and rank > quality):
                ir = ea.emit_ir_from_ssa(routed, physical)
                assert ea.verify_and_score_ir(ir) == score
                print("witness", score, exact, move, "addresses", addresses,
                      "arithmetic gap", arith_gap, "rank", rank, flush=True)
                (HERE/f"{args.label}.ir").write_text(ir)
                best, quality = score, rank
    print("summary", best, dict(counts), flush=True)


if __name__ == "__main__":
    main()
