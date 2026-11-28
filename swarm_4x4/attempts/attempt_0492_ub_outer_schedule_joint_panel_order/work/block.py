"""Transpose square submaps, reversing their product stream inside its old slots."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations, permutations
from pathlib import Path

from adjoint import WORK, ea, score


class TileProbe:
    def __init__(self, anchor):
        self.base, _ = ea.parse_ir_to_ssa(anchor.read_text())
        self.root = {i: i for i in range(32)}
        self.products = {}
        for op in self.base.ops:
            if op.code == "copy":
                self.root[op.dest] = self.root[op.srcs[0]]
            if op.code == "mul":
                a, b = sorted(self.root[src] for src in op.srcs)
                i, k = divmod(a, 4)
                kb, j = divmod(b - 16, 4)
                assert k == kb
                self.products[i, k, j] = op

    def build(self, fixed, ids, lines, route, dual=True, reduction="retain", contracted=None, omit=None):
        if contracted is None:
            contracted = ids
        output_to_inner = dict(zip(ids, contracted, strict=True))
        inner_to_output = dict(zip(contracted, ids, strict=True))
        def include(i, k, j):
            return (i in ids and k in contracted and j in lines if fixed == "A"
                    else j in ids and k in contracted and i in lines)

        def transpose(i, k, j):
            return ((inner_to_output[k], output_to_inner[i], j) if fixed == "A"
                    else (i, output_to_inner[j], inner_to_output[k]))

        def excluded(i, k, j):
            return ((i if fixed == "A" else j), k) == omit

        triples = [t for t in self.products if include(*t) and not excluded(*t)]
        selected = [self.products[t] for t in triples]
        mirror = [self.products[transpose(*t)] for t in reversed(triples)] if dual else selected
        rewrite = {a.dest: b for a, b in zip(selected, mirror, strict=True)}
        out_for = {op.dest: (i, j) for (i, _, j), op in self.products.items()}
        selected_out = {out_for[op.dest] for op in mirror}
        own = dict(out_for)
        for op in self.base.ops:
            if op.code == "add":
                x, y = map(own.__getitem__, op.srcs)
                assert x == y
                own[op.dest] = x

        emitted = []
        ready = set(range(32))
        pending = []
        replicas = defaultdict(list, {i: [i] for i in range(32)})
        next_id = 32 + len(self.base.ops)
        terms = defaultdict(list)
        partial = {}
        selected_count = Counter()
        finished = {}

        def fuse(output):
            if reduction == "fuse" and len(terms[output]) == 5 - len(ids):
                head, *tail = terms[output]
                for term in tail:
                    head = add(head, term)
                finished[output] = head

        def push(op):
            assert op.dest not in ready
            assert all(s in ready for s in op.srcs)
            ready.add(op.dest)
            emitted.append(op)

        def add(lhs, rhs):
            nonlocal next_id
            dest = next_id
            next_id += 1
            push(ea.SSAOp("add", dest, (lhs, rhs)))
            return dest

        def route_src(s):
            home = self.root[s]
            if route == "latest":
                return replicas[home][-1]
            if s in ready:
                return s
            if route == "home":
                return home
            if route == "stage":
                nonlocal next_id
                dest = next_id
                next_id += 1
                push(ea.SSAOp("copy", dest, (replicas[home][-1],)))
                replicas[home].append(dest)
                return dest
            raise ValueError(route)

        # Repair a replica birth moved past a use by the adjoint permutation.
        copies = {op.dest: op for op in self.base.ops if op.code == "copy"}

        def copy_at_need(dest):
            if dest in ready:
                return
            op = copies[dest]
            copy_at_need(op.srcs[0])
            push(op)
            replicas[self.root[op.dest]].append(op.dest)

        def flush():
            for op in list(pending):
                if all(s in ready for s in op.srcs):
                    push(op)
                    pending.remove(op)

        for op in self.base.ops:
            if op.code == "mul":
                target = rewrite.get(op.dest, op)
                sources = target.srcs
                if op.dest in rewrite:
                    if route == "advance":
                        for src in sources:
                            copy_at_need(src)
                    else:
                        sources = tuple(map(route_src, sources))
                push(ea.SSAOp("mul", target.dest, sources))
                output = out_for[target.dest]
                if reduction != "retain" and output in selected_out:
                    if op.dest in rewrite:
                        value = target.dest
                        if output in partial:
                            value = add(partial[output], value)
                        partial[output] = value
                        selected_count[output] += 1
                        if selected_count[output] == len(ids):
                            terms[output].append(value)
                            fuse(output)
                    else:
                        terms[output].append(target.dest)
                        fuse(output)
            elif op.code == "copy":
                copy_at_need(op.dest)
            elif reduction == "retain" or own[op.dest] not in selected_out:
                pending.append(op)
            flush()
        assert not pending
        outs = list(self.base.outputs)
        for i, j in selected_out if reduction == "partial" else ():
            head, *tail = terms[i, j]
            for term in tail:
                head = add(head, term)
            outs[4*i+j] = head

        for (i, j), value in finished.items():
            outs[4*i+j] = value

        used = set(outs)
        live = []
        for op in reversed(emitted):
            if op.dest in used:
                live.append(op)
                used.update(op.srcs)
        return ea.canonicalize_ssa(ea.SSAProgram(live[::-1], tuple(outs)))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--anchor", type=Path, default=WORK / "control.ir")
    parser.add_argument("--mode", choices=("quick", "expanded", "partial", "rectangles", "fuse"), default="quick")
    args = parser.parse_args()
    probe = TileProbe(args.anchor)
    pattern = {
        "quick": ((2, 1), (3, 1), (4, 1)),
        "expanded": ((2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (4, 4)),
        "partial": ((2, 1), (3, 1), (4, 1)),
        "rectangles": ((2, 1),),
        "fuse": ((2, 1), (3, 1), (4, 1)),
    }[args.mode]
    reduction = args.mode if args.mode in ("partial", "fuse") else "retain"
    if reduction == "retain":
        control = probe.build("A", (0, 1), (0,), "home", dual=False)
        result, exact, _, peak = score(control, 10)
        print("control", result, exact, peak, flush=True)

    seen = set()
    best = float("inf")
    for fixed in "BA":
        for size, nlines in pattern:
            for ids in combinations(range(4), size):
                for lines in combinations(range(4), nlines):
                    contracted_sets = (permutations(range(4), size) if args.mode == "rectangles"
                                       else (ids,))
                    routes = ("advance", "home") if args.mode == "rectangles" else ("home", "latest", "stage")
                    for contracted in contracted_sets:
                        for route in routes:
                            pg = probe.build(fixed, ids, lines, route, reduction=reduction,
                                             contracted=contracted)
                            key = tuple(pg.ops), pg.outputs
                            if key in seen:
                                continue
                            seen.add(key)
                            cost, exact, ir, peak = score(pg, 1.5)
                            tag = (fixed, ids, contracted, lines, route)
                            print(tag, cost, int(exact), peak, flush=True)
                            if exact and cost < best:
                                best = cost
                                stem = f"block-{args.mode}-{args.anchor.stem}"
                                (WORK / f"{stem}.ir").write_text(ir)
                                (WORK / f"{stem}.txt").write_text(repr(tag) + "\n")
    print("done", len(seen), best, flush=True)


if __name__ == "__main__":
    main()
