"""Find and physically replay archive walks modulo closed-output permutations."""
from array import array
from collections import Counter, defaultdict
from pathlib import Path
import argparse
import json
import sys

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0598_ub_outer_tempering_*/work"))))
from archive_graph import ARCHIVE, FROZEN, CELLS, Graph, TIER, abstract, score_4x4


def closed_key(key):
    built = int.from_bytes(key[:8], "little")
    profiles = [0] * 16
    retained = array("H")
    tags = array("H")
    tags.frombytes(key[8:])
    for tag in tags:
        output = (tag >> 3) - 33
        if output >= 0 and ((built >> (4 * output)) & 15) == 15:
            profiles[output] = profiles[output] * 9 + (tag & 7) + 1
        else:
            retained.append(tag)
    retained.append(0)
    retained.extend(sorted(p for p in profiles if p))
    return key[:8] + retained.tobytes()


def quotient(graph):
    index = {}
    renaming = array("I", [0, 1]) + array("I", [0]) * (len(graph.members) - 2)
    nontrivial = set()
    active = set()
    for key, u in graph.quotient_ids.items():
        enc = closed_key(key)
        v = index.setdefault(enc, 2 + len(index))
        renaming[u] = v
    # Mark duplicates with a separate pass. The last inserted slot may repeat.
    seen = bytearray(len(index) + 2)
    for key, u in graph.quotient_ids.items():
        v = renaming[u]
        if seen[v]:
            nontrivial.add(v)
            if key[:8] != b"\xff" * 8:
                active.add(v)
        seen[v] = 1
    return renaming, len(index) + 2, nontrivial, active


def group_cut(cut):
    built, entries = cut
    fixed = []
    outputs = defaultdict(list)
    for tag, addr in entries:
        code = abstract(tag)
        label = (code >> 3) - 33
        if label >= 0 and ((built >> (4 * label)) & 15) == 15:
            outputs[label].append((code & 7, addr))
        else:
            fixed.append((code, addr))
    profiles = defaultdict(dict)
    for label, values in outputs.items():
        values.sort()
        profiles[tuple(t for t, _ in values)][label] = [a for _, a in values]
    return sorted(fixed), profiles


def virtual_cut(key):
    """Build a tier-correct coordinate frame for a paid edge's labeled source."""
    tags = array("H")
    tags.frombytes(key[8:])
    cells_by_tier = [iter(range(tier * tier + 1, (tier + 1) ** 2 + 1)) for tier in range(8)]
    entries = []
    for tag in tags:
        code, tier = divmod(tag, 8)
        # The arbitrary singleton mask encodes an output group. Physical
        # masks are tracked by the actual IR, never by these virtual tags.
        poly = code if code <= 32 else 33 + 16 * (code - 33)
        entries.append((poly * 8 + tier, next(cells_by_tier[tier])))
    return int.from_bytes(key[:8], "little"), entries


def replay(graph, edges):
    prog, cuts = graph.archived(edges[0][3])
    lines = [",".join(map(str, prog[0]))]
    prior = cuts[0]
    layout = {a: a for a in CELLS}
    owners = list(range(16))
    switches = []
    for source, _, _, n, step in edges[1:]:
        if n == -1:
            fresh = virtual_cut(graph.paid_frames[source])
        else:
            prog, cuts = graph.archived(n)
            fresh = cuts[step]
        if prior is not fresh:
            assert prior[0] == fresh[0]
            fixed, groups = group_cut(prior)
            incoming, new_groups = group_cut(fresh)
            assert [i for i, _ in fixed] == [i for i, _ in incoming]
            assert groups.keys() == new_groups.keys()
            mapping = {b: layout[a] for (_, a), (_, b) in zip(fixed, incoming)}
            new_owners = list(range(16))
            changed = []
            changed_reducing = []
            for profile, old in groups.items():
                new = new_groups[profile]
                shared = old.keys() & new.keys()
                pairs = [(i, i) for i in sorted(shared)]
                pairs += list(zip(sorted(old.keys() - shared), sorted(new.keys() - shared), strict=True))
                for i, j in pairs:
                    new_owners[j] = owners[i]
                    mapping.update((b, layout[a]) for a, b in zip(old[i], new[j], strict=True))
                    if i != j:
                        changed.append((i, j))
                        if len(profile) > 1:
                            changed_reducing.append((i, j))
            if changed:
                switches.append(dict(step=len(lines)-1, built=prior[0].bit_count(),
                                     exchanged=changed, reducing=changed_reducing))
            used = set(mapping.values())
            for tier in range(1, 9):
                free = [a for a in CELLS if a not in used and TIER[a] == tier]
                unbound = [a for a in CELLS if a not in mapping and TIER[a] == tier]
                mapping.update(zip(unbound, free, strict=True))
            layout, owners = mapping, new_owners
        if n == -1:
            group, x, y, dest = step
            needed = [group * 8 + x, group * 8 + y]
            chosen = []
            kept = []
            for tag, addr in fresh[1]:
                code = abstract(tag)
                if code in needed:
                    needed.remove(code)
                    chosen.append(addr)
                else:
                    kept.append((tag, addr))
            assert not needed and len(chosen) == 2
            occupied = {addr for _, addr in kept}
            dst = next(a for a in CELLS if a not in occupied and TIER[a] == dest + 1)
            lines.append("add " + ",".join(str(layout[a]) for a in (dst, *chosen)))
            kept.append(((33 + 16 * (group - 33)) * 8 + dest, dst))
            prior = fresh[0], kept
        elif step == len(prog[1]):
            outputs = [0] * 16
            for label, addr in enumerate(prog[2]):
                outputs[owners[label]] = layout[addr]
            lines.append(",".join(map(str, outputs)))
        else:
            op, dst, sources = prog[1][step]
            lines.append(op + " " + ",".join(str(layout[a]) for a in (dst, *sources)))
            prior = cuts[step + 1]
    return "\n".join(lines) + "\n", switches


def reducing_signature(key):
    """Identify closed fibers whose next suffix operations still include ADDs."""
    built = int.from_bytes(key[:8], "little")
    counts = Counter()
    tags = array("H")
    tags.frombytes(key[8:])
    for tag in tags:
        output = (tag >> 3) - 33
        if output >= 0 and ((built >> (4 * output)) & 15) == 15:
            counts[output] += 1
    return tuple(tag for tag in tags if counts.get((tag >> 3) - 33, 0) > 1)


def recolor(graph, candidates, prev, succ, count, label):
    sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0062_ub_outer_tempering_*/work"))))
    from exact_alloc import (emit_ir_from_ssa, extract_liveness_and_cliques,
                             parse_ir_to_ssa, solve_tier_exact)
    signatures = set()
    results = Counter()
    best = 10**9
    for raw, entry, exit_ in sorted(candidates):
        ir, swaps = replay(graph, joined_path(graph, prev, succ, entry, exit_))
        assert swaps and score_4x4(ir) == raw
        prog, _ = parse_ir_to_ssa(ir)
        _, _, _, reads, cliques, _ = extract_liveness_and_cliques(prog)
        sig = tuple(reads), frozenset(frozenset(clique) for clique in cliques)
        if sig in signatures:
            continue
        signatures.add(sig)
        assignment, cost, exact = solve_tier_exact(prog, max_tier=8, time_limit=2)
        results[raw, cost, exact] += 1
        if assignment is not None and cost < best:
            best = cost
            colored = emit_ir_from_ssa(prog, assignment)
            assert score_4x4(colored) == cost
            (WORK / f"colored-{label}.ir").write_text(colored)
        if best < 665 or len(signatures) == count:
            break
    return dict(tested=len(signatures), best=best,
                scores=[[*row, n] for row, n in sorted(results.items())])


def joined_path(graph, prev, succ, entry, exit_):
    e, f = graph.links[entry], graph.links[exit_]
    return (graph.path(graph.classes[e[0]], prev, True) + [e, f]
            + graph.path(graph.classes[f[1]], succ, True, reverse=True))


def main(limit, color_count, paid, new_merge):
    census = json.loads((ARCHIVE / "census.json").read_text())
    paths = [FROZEN, *[ATTEMPTS / p for score, p in census if score <= 2000][:limit]]
    graph = Graph(paths)
    observed, _ = graph.distances(True)
    observed_best = observed[1]
    del observed
    if paid:
        from paid_merge import synthesize
        paid_edges, _, observed_pairs = synthesize(graph)
        added = len(paid_edges.keys() - observed_pairs)
        graph.links.extend(paid_edges.values())
        print(f"paid arcs {len(paid_edges)}, new labeled endpoint pairs {added}", flush=True)
        paid_sources = {a for a, _, _, _, _ in paid_edges.values()}
        graph.paid_frames = {graph.representatives[u]: key for key, u in graph.quotient_ids.items()
                             if graph.representatives[u] in paid_sources}
        del paid_edges, observed_pairs, paid_sources
        labeled, _ = graph.distances(True)
        labeled_best = labeled[1]
        del labeled
    else:
        labeled_best = observed_best
    run_label = f"{limit}-paid" if paid else str(limit)
    if new_merge:
        run_label += "-new-merge"
    renaming, size, merged, active = quotient(graph)
    labeled_classes = graph.classes
    graph.classes = array("I", (renaming[u] for u in graph.classes))
    graph.members = range(size)
    left, prev = graph.distances(True)
    right, succ = graph.distances(True, reverse=True)
    metrics = dict(compatible=len(paths)-graph.skipped, skipped=graph.skipped,
                   cuts=graph.cuts, arcs=len(graph.links), labeled_states=len(renaming)-2,
                   orbit_states=size-2, merged_orbits=len(merged),
                   merged_before_last_product=len(active), labeled_observed_best=observed_best,
                   labeled_best=labeled_best, orbit_best=left[1])
    if paid:
        metrics["new_paid_endpoint_pairs"] = added
    print(metrics, flush=True)

    def save(name, edges, price):
        ir, swaps = replay(graph, edges)
        assert score_4x4(ir) == price, (name, price, score_4x4(ir))
        (WORK / f"{name}-{run_label}.ir").write_text(ir)
        metrics[name] = dict(cost=price, swaps=swaps, paid=sum(e[3] == -1 for e in edges))

    save("shortest", graph.path(1, prev, True), left[1])

    # Exact minimum through a nonidentity match. For each outgoing labeled
    # state, only the two cheapest incoming distinct labels can matter.
    incoming = defaultdict(dict)
    for edge_index, (a, b, cost, _, _) in enumerate(graph.links):
        orbit = graph.classes[b]
        if orbit in merged:
            label = labeled_classes[b]
            trial = (left[graph.classes[a]] + cost, edge_index)
            if trial < incoming[orbit].get(label, (10**9, -1)):
                incoming[orbit][label] = trial
    cheapest = {v: sorted((c, idx, label) for label, (c, idx) in d.items())[:2]
                for v, d in incoming.items()}
    signatures = {u: reducing_signature(key) for key, u in graph.quotient_ids.items()
                  if renaming[u] in merged}
    reducing = {}
    for v, entries in incoming.items():
        by_sig = {}
        for label, (cost, idx) in entries.items():
            sig = signatures[label]
            by_sig[sig] = min(by_sig.get(sig, (10**9, -1)), (cost, idx))
        if len(by_sig) > 1:
            reducing[v] = sorted((cost, idx, sig) for sig, (cost, idx) in by_sig.items())[:2]
    metrics["merged_reducing_orbits"] = len(reducing)
    metrics["merged_reducing_before_last_product"] = len(reducing.keys() & active)
    best = {}
    candidates = set()
    for edge_index, (a, b, cost, _, _) in enumerate(graph.links):
        v = graph.classes[a]
        if v not in cheapest:
            continue
        pools = [(cheapest[v], labeled_classes[a], ("forced", "active") if v in active else ("forced",))]
        if v in reducing:
            kinds = ("reducing", "active_reducing") if v in active else ("reducing",)
            pools.append((reducing[v], signatures[labeled_classes[a]], kinds))
        for choices, own, kinds in pools:
            for price, entry, label in choices:
                if label == own:
                    continue
                trial = (price + cost + right[graph.classes[b]], entry, edge_index)
                for kind in kinds:
                    if trial < best.get(kind, (10**9, -1, -1)):
                        best[kind] = trial
                if color_count and trial[0] <= 675 and ("active" in kinds or "reducing" in kinds):
                    candidates.add(trial)
                break
    if paid:
        # Force at least one paid edge while retaining the new free-equivalence
        # distances on both sides, even if the unrestricted minimum avoids it.
        paid_best = min((left[graph.classes[a]] + cost + right[graph.classes[b]], idx)
                        for idx, (a, b, cost, n, _) in enumerate(graph.links) if n == -1)
        price, idx = paid_best
        edge = graph.links[idx]
        route = (graph.path(graph.classes[edge[0]], prev, True) + [edge]
                 + graph.path(graph.classes[edge[1]], succ, True, reverse=True))
        save("forced_paid", route, price)
    for name, (price, entry, exit_) in best.items():
        save(name, joined_path(graph, prev, succ, entry, exit_), price)
        assert metrics[name]["swaps"]
        if "reducing" in name:
            assert any(swap["reducing"] for swap in metrics[name]["swaps"])
    if new_merge:
        from quotient_add import one_new_merge
        counts, edge = one_new_merge(graph, renaming, left, right)
        metrics["novel_merge_screen"] = dict(counts)
        if edge is not None:
            a, b, cost, _, _ = edge
            route = (graph.path(graph.classes[a], prev, True) + [edge]
                     + graph.path(graph.classes[b], succ, True, reverse=True))
            save("novel_merge", route, left[graph.classes[a]] + cost + right[graph.classes[b]])
    (WORK / f"result-{run_label}.json").write_text(json.dumps(metrics, indent=2) + "\n")
    print(json.dumps(metrics), flush=True)
    if color_count:
        result = recolor(graph, candidates, prev, succ, color_count, run_label)
        result["eligible"] = len(candidates)
        (WORK / f"recolor-{run_label}.json").write_text(json.dumps(result, indent=2) + "\n")
        print(result, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("limit", type=int)
    parser.add_argument("--recolor", type=int, default=0)
    parser.add_argument("--paid", action="store_true")
    parser.add_argument("--new-merge", action="store_true")
    args = parser.parse_args()
    main(args.limit, args.recolor, args.paid or args.new_merge, args.new_merge)
