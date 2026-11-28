"""Exact allocation of cross-output product sharing on the dispatch trace."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
sys.path.insert(0, str(next((SWARM / "attempts").glob("attempt_0075_*/work"))))
import exact_alloc as ea

ea.TIER_CAPS_8 = tuple(2*t - 1 for t in range(1, 100))
Op = ea.SSAOp


class Anchor:
    def __init__(self, raw):
        self.base, self.address = ea.parse_ir_to_ssa(raw)
        self.root = {i: i for i in range(32)}
        self.birth = {i: -1 for i in range(32)}
        self.last = defaultdict(lambda: -1)
        self.products = {}
        self.consumer = {}
        for slot, op in enumerate(self.base.ops):
            self.birth[op.dest] = slot
            for source in op.srcs:
                self.last[source] = slot
                self.consumer[source] = slot
            if op.code == "copy":
                self.root[op.dest] = self.root[op.srcs[0]]
            if op.code == "mul":
                a, b = sorted(self.root[s] for s in op.srcs)
                i, k = divmod(a, 4)
                kb, j = divmod(b-16, 4)
                assert k == kb
                self.products[i, k, j] = slot

    def pick(self, root, cut, route):
        if route == "home":
            return root
        return min(
            (s for s, family in self.root.items() if family == root and self.birth[s] < cut),
            key=lambda s: (self.last[s] < cut, ea.addr_cost(self.address[s]), -self.last[s]),
        )

    def build(self, pairs, mode, prep, route, control=False):
        before, after, replace = defaultdict(list), defaultdict(list), {}
        next_id = 32 + len(self.base.ops)

        def emit(where, slot, code, *srcs):
            nonlocal next_id
            v = next_id
            next_id += 1
            where[slot].append(Op(code, v, srcs))
            return v

        ops = self.base.ops
        entries = []
        for donor, target in pairs:
            d, t = ops[donor], ops[target]
            common = set(map(self.root.get, d.srcs)) & set(map(self.root.get, t.srcs))
            x, = common
            y, = set(map(self.root.get, d.srcs)) - common
            z, = set(map(self.root.get, t.srcs)) - common
            xs, = (s for s in t.srcs if self.root[s] == x)
            zs, = (s for s in t.srcs if self.root[s] == z)
            entries.append((donor, target, d.dest, t.dest, xs, zs, y, z))

        first = min(entries, key=lambda entry: entry[1])
        d, t, _, _, _, zs, y, z = first
        if prep == "capture":
            cut = self.birth[zs] if zs >= 32 else t
        elif prep == "donor":
            cut = min(d, t)
        elif prep == "latest":
            cut = t
        else:
            raise ValueError(prep)
        if not control:
            ysrc, zsrc = (self.pick(r, cut, route) for r in (y, z))
            shared = emit(before, cut, "add", ysrc, zsrc)
            assert all({a, b} == {y, z} for *_, a, b in entries)
            prepared = {target: shared for _, target, *_ in entries}
        else:
            split = {z: emit(before, cut, "copy", self.pick(z, cut, route))
                     for z in dict.fromkeys(entry[-1] for entry in entries)}
            prepared = {target: split[z] for _, target, *_, z in entries}

        decode_modes = (mode,) * len(entries) if isinstance(mode, str) else tuple(mode)
        for (donor, target, dv, tv, xs, zs, y, z), decode in zip(entries, decode_modes, strict=True):
            mixed = xs, prepared[target]
            if decode == "product":
                assert donor < target
                tmp = next_id
                next_id += 1
                replace[target] = Op("mul", tmp, mixed)
                after[target].append(Op("copy" if control else "sub", tv,
                                        (tmp,) if control else (tmp, dv)))
                continue
            replace[target] = Op("mul", tv, mixed)
            slot = self.consumer[tv]
            if decode == "final":
                while ops[slot].dest not in self.base.outputs:
                    slot = self.consumer[ops[slot].dest]
            op = ops[slot]
            assert op.code == "add" and slot not in replace
            if decode == "sibling":
                sibling, = (s for s in op.srcs if s != tv)
                cut = max(self.birth[sibling], donor)
                assert cut < slot
                corr = emit(after, cut, "copy" if control else "sub",
                            *((sibling,) if control else (sibling, dv)))
                replace[slot] = Op("add", op.dest, (corr, tv))
            else:
                assert donor < slot
                tmp = next_id
                next_id += 1
                replace[slot] = Op("add", tmp, op.srcs)
                after[slot].append(Op("copy" if control else "sub", op.dest,
                                      (tmp,) if control else (tmp, dv)))
        result = []
        for slot, op in enumerate(ops):
            result.extend(before[slot])
            result.append(replace.get(slot, op))
            result.extend(after[slot])
        return ea.canonicalize_ssa(ea.SSAProgram(result, self.base.outputs))

    def paired(self, ks):
        for k, axis, line in product(ks, range(2), range(4)):
            slots = [self.products[line, k, j] if axis == 0
                     else self.products[j, k, line] for j in range(4)]
            for a, b in permutations(slots, 2):
                if a < b:
                    yield ((a, b),)

    def rectangles(self, ks):
        for k, axis in product(ks, range(2)):
            for x1, x2 in combinations(range(4), 2):
                for y, z in permutations(range(4), 2):
                    def at(a, b):
                        return self.products[a, k, b] if axis == 0 else self.products[b, k, a]
                    yield ((at(x1, y), at(x1, z)), (at(x2, z), at(x2, y)))


def eligible(anchor, pairs, mode):
    decode_modes = (mode,) * len(pairs) if isinstance(mode, str) else tuple(mode)
    for (donor, target), decode in zip(pairs, decode_modes, strict=True):
        if decode == "product" and donor >= target:
            return False
        first = anchor.consumer[anchor.base.ops[target].dest]
        if decode in ("sibling", "first") and donor >= first:
            return False
        if decode == "final":
            slot = first
            while anchor.base.ops[slot].dest not in anchor.base.outputs:
                slot = anchor.consumer[anchor.base.ops[slot].dest]
            if donor >= slot:
                return False
    return True


def score(pg, seconds):
    peak = ea.extract_liveness_and_cliques(pg)[-1]
    tiers = (peak+2)//2
    alloc, cost, optimal = ea.solve_tier_exact(pg, max_tier=tiers, time_limit=seconds)
    ir = ea.emit_ir_from_ssa(pg, alloc) if alloc is not None else None
    if ir is not None:
        assert ea.verify_and_score_ir(ir) == cost
    return cost, optimal, ir, peak


def main():
    mode = sys.argv[1]
    seconds = float(sys.argv[2]) if len(sys.argv) > 2 else 1.0
    anchor = Anchor((WORK/"control.ir").read_text())
    if mode == "pilot":
        pairs_list = anchor.paired([3])
        variants = list(product(("product", "final"), ("latest",), ("live",)))
    elif mode == "opposed":
        pairs_list = anchor.rectangles([3, 2, 1, 0])
        variants = list(product(("final", "first", "sibling"), ("latest", "capture", "donor"), ("live", "home")))
    else:
        raise ValueError(mode)

    best = float("inf")
    counts, scores = Counter(), Counter()
    seen = set()
    for pairs in pairs_list:
        for decode, prep, route in variants:
            if not eligible(anchor, pairs, decode):
                continue
            pg = anchor.build(pairs, decode, prep, route)
            key = tuple(pg.ops), pg.outputs
            if key in seen:
                continue
            seen.add(key)
            cost, optimal, ir, peak = score(pg, seconds)
            spec = dict(pairs=pairs, decode=decode, prep=prep, route=route)
            print(json.dumps(dict(spec, cost=cost, optimal=optimal, peak=peak)), flush=True)
            counts["exact" if optimal else "unresolved"] += 1
            if optimal:
                scores[cost] += 1
            if ir is not None and cost < best:
                best = cost
                (WORK/f"{mode}_best.ir").write_text(ir)
                (WORK/f"{mode}_best.json").write_text(json.dumps(dict(spec, cost=cost, optimal=optimal, peak=peak))+"\n")
    print("summary", counts, sorted(scores.items()), flush=True)


if __name__ == "__main__":
    main()
