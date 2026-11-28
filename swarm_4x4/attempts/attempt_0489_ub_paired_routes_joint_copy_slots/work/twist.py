"""Conjugate an interior fragment by a symmetry of its product set."""
import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parents[1].glob("attempt_0244*/work"))))
from shear import certified_floor, ea

IDENTITY = tuple(range(4))
TRIPLES = tuple(product(IDENTITY, repeat=3))


def symmetries(full):
    if full:
        axes = tuple(permutations(IDENTITY))
        yield from product(axes, axes, axes, (False, True))
        return
    for axis, (a,b) in product(range(3), combinations(IDENTITY, 2)):
        perm = list(IDENTITY)
        perm[a], perm[b] = perm[b], perm[a]
        maps = [IDENTITY] * 3
        maps[axis] = tuple(perm)
        yield *maps, False
    yield IDENTITY, IDENTITY, IDENTITY, True


def map_tags(symmetry):
    rows, inner, cols, transpose = symmetry
    tags = {}
    for a,b in product(IDENTITY, repeat=2):
        tags[("A", a, b)] = (
            ("B", inner[b], rows[a]) if transpose else ("A", rows[a], inner[b])
        )
        tags[("B", a, b)] = (
            ("A", cols[b], inner[a]) if transpose else ("B", inner[a], cols[b])
        )
        out = 4 * cols[b] + rows[a] if transpose else 4 * rows[a] + cols[b]
        for mask in range(1, 16):
            new_mask = sum(1 << inner[k] for k in IDENTITY if mask & (1 << k))
            tags[("C", 4 * a + b, mask)] = ("C", out, new_mask)
    return tags


def fiber_actions():
    """Permute row/column coordinates on one contraction slice only."""
    axes = tuple(permutations(IDENTITY))
    for layer, rows, cols, transpose in product(IDENTITY, axes, axes, (False, True)):
        if rows == cols == IDENTITY and not transpose:
            continue
        yield layer, (rows, IDENTITY, cols, transpose)


def action_data(symmetry, layer, order, tags):
    rows, inner, cols, transpose = symmetry
    mapped_tags = map_tags(symmetry)

    def move(i, k, j):
        if layer is not None and k != layer:
            return i, k, j
        return (cols[j], inner[k], rows[i]) if transpose else (rows[i], inner[k], cols[j])

    def move_tag(tag):
        kind, a, b = tag
        if layer is None:
            return mapped_tags[tag]
        if kind == "A":
            return mapped_tags[tag] if b == layer else tag
        if kind == "B":
            return mapped_tags[tag] if a == layer else tag
        if not b & (1 << layer):
            return tag
        i, j = divmod(a, 4)
        terms = tuple(sorted(move(i, k, j) for k in IDENTITY if b & (1 << k)))
        outputs = {4*r+c for r,_,c in terms}
        if len(outputs) == 1:
            return "C", outputs.pop(), b
        return "mixed output", terms

    return tuple(move(*triple) for triple in order), {v: move_tag(t) for v,t in tags.items()}


def signature(order):
    """Canonical product order under simultaneous global axis relabeling."""
    signatures = []
    for axes in ((0,1,2), (2,1,0)):
        renaming = [{}, {}, {}]
        signatures.append(tuple(tuple(names.setdefault(triple[axis], len(names))
                                      for axis, names in zip(axes, renaming))
                                for triple in order))
    return min(signatures)


def one_cut_equivalent(before, after):
    """Can independent global symmetries on two sides explain this order?"""
    def longest(source, target, axes):
        forward = [{}, {}, {}]
        reverse = [{}, {}, {}]
        for count, (original, changed) in enumerate(zip(source, target), 1):
            for column, axis in enumerate(axes):
                a, b = original[axis], changed[column]
                if forward[column].setdefault(a, b) != b or reverse[column].setdefault(b, a) != a:
                    return count - 1
        return len(before)

    orientations = ((0, 1, 2), (2, 1, 0))
    head = max(longest(before, after, axes) for axes in orientations)
    tail = max(longest(before[::-1], after[::-1], axes) for axes in orientations)
    return max(1, len(before) - tail) <= min(len(before) - 1, head)


def child(parent, tags, transformed, left, right, boundary):
    actual = {v: tags[v] for v in range(32)}
    available = defaultdict(list)
    for v, tag in actual.items():
        available[tag].append(v)
    ops = []
    for index, op in enumerate(parent.ops):
        inside = left <= index < right
        expected = transformed if inside else tags
        sources = []
        for v in op.srcs:
            need = expected[v]
            if actual[v] == need:
                sources.append(v)
            elif available[need]:
                sources.append(available[need][0 if boundary[int(index >= right)] else -1])
            else:
                return None
        ops.append(ea.SSAOp(op.code, op.dest, tuple(sources)))
        actual[op.dest] = expected[op.dest]
        available[actual[op.dest]].append(op.dest)
    outputs = []
    for v in parent.outputs:
        if actual[v] == tags[v]:
            outputs.append(v)
        elif available[tags[v]]:
            outputs.append(available[tags[v]][-1])
        else:
            return None
    return ea.canonicalize_ssa(ea.SSAProgram(ops, tuple(outputs)))


def run(args):
    ir = Path(args.parent).read_text()
    assert ea.verify_and_score_ir(ir) == 665
    parent, _ = ea.parse_ir_to_ssa(ir)
    parent = ea.canonicalize_ssa(parent)
    tags = ea.decompile_semantics(parent)
    muls = [(index, tags[op.dest]) for index, op in enumerate(parent.ops) if op.code == "mul"]
    assert len(muls) == 64
    order = tuple((c//4, m.bit_length()-1, c%4) for _, (_, c,m) in muls)
    assert set(order) == set(TRIPLES)
    original = signature(order)

    @cache
    def quotient_test(p, q, middle):
        after = order[:p] + middle + order[q:]
        if args.irreducible:
            return one_cut_equivalent(order, after)
        return signature(after) == original

    positions = {index: cut for cut, (index, _) in enumerate(muls, 1)}
    if args.all_gaps:
        starts = range(1, len(parent.ops))
        counts = [0]
        for op in parent.ops:
            counts.append(counts[-1] + (op.code == "mul"))
        cuts = [(left, right, counts[left], counts[right])
                for left, right in combinations(starts, 2) if 0 < counts[left] < counts[right] < 64]
    else:
        starts = [index + 1 for index, _ in muls[:-1]]
        cuts = [(left, right, positions[left-1], positions[right-1])
                for left, right in combinations(starts, 2)]
    @cache
    def interface(left, right):
        incoming = {v for op in parent.ops[left:right] for v in op.srcs if v < 32 + left}
        outgoing = {}
        for index, op in enumerate(parent.ops[right:], right):
            for v in op.srcs:
                if 32 + left <= v < 32 + right:
                    outgoing.setdefault(v, index)
        for v in parent.outputs:
            if 32 + left <= v < 32 + right:
                outgoing.setdefault(v, len(parent.ops))
        return tuple(sorted(incoming)), tuple(sorted(outgoing.items()))

    prefix_tags = [set(tags[v] for v in range(32))]
    births_by_tag = defaultdict(list)
    for index, op in enumerate(parent.ops):
        tag = tags[op.dest]
        prefix_tags.append(prefix_tags[-1] | {tag})
        births_by_tag[tag].append(index)

    @cache
    def right_fallback(tag, right, use):
        return any(right <= birth < use for birth in births_by_tag[tag])

    stats = Counter()
    seen = set()
    equivalent = set()
    upper = float("inf")
    best_preference = (False, float("-inf"))
    minimum_floor = float("inf")
    singleton_bits = {triple: 1 << index for index, triple in enumerate(order)}
    cuts_by_products = defaultdict(list)
    for left, right, p, q in cuts:
        cuts_by_products[p,q].append((left,right))
    actions = fiber_actions() if args.fibers else ((None, sym) for sym in symmetries(args.full))
    for layer, symmetry in actions:
        moved, transformed = action_data(symmetry, layer, order, tags)
        if moved == order:
            continue
        prefix_difference = [0]
        differences = [0]
        for index, (before, after) in enumerate(zip(order,moved,strict=True)):
            prefix_difference.append(prefix_difference[-1] ^ (1 << index) ^ singleton_bits[after])
            differences.append(differences[-1] + (after != before))
        groups = defaultdict(list)
        for p in range(1,64):
            diff = prefix_difference[p]
            if diff or not args.strict:
                groups[diff].append(p)
        for p,q in (pair for group in groups.values() for pair in combinations(group,2)):
            if differences[p] == differences[q]:
                continue
            stats["stable intervals"] += 1
            if quotient_test(p, q, moved[p:q]):
                stats["one-cut equivalents" if args.irreducible else "global equivalents"] += 1
                continue
            for left,right in cuts_by_products[p,q]:
                incoming, outgoing = interface(left, right)
                stats["windows tried"] += 1
                prefix = prefix_tags[left]
                incoming_tags = tuple(transformed[v] for v in incoming)
                if any(tag not in prefix for tag in incoming_tags):
                    stats["missing incoming"] += 1
                    continue
                middle_tags = tuple(transformed[v] for v in range(32 + left, 32 + right))
                available_at_right = prefix | set(middle_tags)
                if any(tags[v] not in available_at_right and not right_fallback(tags[v], right, use)
                       for v,use in outgoing):
                    stats["missing outgoing"] += 1
                    continue
                effect = (left, right, incoming_tags, middle_tags)
                if effect in equivalent:
                    stats["duplicate window effects"] += 1
                    continue
                equivalent.add(effect)
                for boundary in (product((False,True), repeat=2) if args.routes else [(False,False)]):
                    stats["interfaces tried"] += 1
                    trace = child(parent,tags,transformed,left,right,boundary)
                    assert trace is not None
                    assert ea.verify_classical_ssa(trace)
                    # Equality of ordered SSA edges and outputs.
                    key = tuple((op.code, tuple(sorted(op.srcs))) for op in trace.ops), trace.outputs
                    strict = bool(prefix_difference[p])
                    if key in seen:
                        continue
                    seen.add(key)
                    stats["distinct"] += 1
                    stats["neither prefix stable"] += strict
                    floor,scale = certified_floor(trace)
                    lower = (floor+scale-1)//scale
                    minimum_floor = min(minimum_floor,lower)
                    if lower >= 665:
                        stats["664 excluded"] += 1
                    _, start, stop, _, _, _ = ea.extract_liveness_and_cliques(trace)
                    preference = (strict, -sum(b-a for a,b in zip(start,stop)))
                    if lower > upper or (lower == upper and preference <= best_preference):
                        continue
                    loc, cost, exact = ea.solve_tier_exact(trace, max_tier=8,time_limit=4)
                    if loc is None:
                        stats["unresolved allocation"] += 1
                        continue
                    if cost < upper or (cost == upper and preference > best_preference):
                        best_preference = preference
                        ir = ea.emit_ir_from_ssa(trace,loc)
                        assert ea.verify_and_score_ir(ir) == cost
                        upper = cost
                        path = WORK / f"{args.label}.ir"
                        path.write_text(ir)
                        print("witness",cost,lower,exact,"cuts",left,right,"symmetry",symmetry,
                              "layer",layer,"routes",boundary,"neither prefix stable",strict,flush=True)
                        if upper < 665:
                            break
                if upper < 665:
                    break
            if upper < 665:
                break
        if upper < 665:
            break
        if stats["distinct"] and (args.full or args.fibers):
            if stats["distinct"] // 100 > stats["reported"]:
                stats["reported"] = stats["distinct"] // 100
                print("progress", dict(stats), "floor",minimum_floor,"upper",upper,flush=True)
    print("total", dict(stats), "floor",minimum_floor,"upper",upper,flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--parent", default=str(WORK/"control.ir"))
    parser.add_argument("--label", default="pilot")
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--all-gaps", action="store_true")
    parser.add_argument("--routes", action="store_true")
    parser.add_argument("--strict", action="store_true")
    parser.add_argument("--fibers", action="store_true")
    parser.add_argument("--irreducible", action="store_true")
    run(parser.parse_args())
