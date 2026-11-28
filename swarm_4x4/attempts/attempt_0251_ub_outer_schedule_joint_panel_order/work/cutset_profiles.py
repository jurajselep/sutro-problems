"""Check a storage cutoff by alternating exact coloring and ready-frontier DP."""
import argparse
from collections import Counter
from pathlib import Path
from time import monotonic

from ortools.sat.python import cp_model

from frontier_profiles import WORK, ea, mask, subset
from joint_profiles import cuts, maximal, ssa_ids
from storage_dual import install_bound


def graph(pg, life, left, right, band):
    n, birth, end, _, _, _ = life
    local = pg.ops[left:right]
    m = len(local)
    finish = (1 << m) - 1
    users = [0] * n
    prerequisites = []
    for j, op in enumerate(local):
        for src in op.srcs:
            users[src] |= 1 << j
        prerequisites.append(mask(birth[v]-left-1 for v in op.srcs if birth[v] > left))
    relevant = [(1 << v, 0 if birth[v] <= left else 1 << (birth[v]-left-1),
                 users[v], end[v] > right)
                for v in range(n) if birth[v] <= right and end[v] > left]

    layers = [[0]]
    next_masks = {}
    for step in range(m):
        following = set()
        for done in layers[-1]:
            successors = []
            for j in range(max(0,step-band), min(m,step+band+1)):
                bit = 1 << j
                if done & bit or prerequisites[j] & ~done:
                    continue
                moved = done | bit
                successors.append(moved)
                following.add(moved)
            next_masks[done] = successors
        layers.append(sorted(following))

    viable = {finish}
    for layer in reversed(layers[:-1]):
        for done in layer:
            next_masks[done] = [nxt for nxt in next_masks[done] if nxt in viable]
            if next_masks[done]:
                viable.add(done)
    cliques = {
        done: sum(bit for bit, producer, consumers, outgoing in relevant
                  if (not producer or done & producer)
                  and (outgoing or consumers & (finish ^ done)))
        for done in viable
    }
    mandatory = []
    for layer in layers:
        possible = [cliques[d] for d in layer if d in viable]
        common = possible[0]
        for clique in possible[1:]:
            common &= clique
        mandatory.append(common)
    return next_masks, cliques, mandatory, finish


def ready_path(graph_data, allowed):
    following, cliques, _, finish = graph_data
    predecessors = {0: None}
    queue = [0]
    blocked = set()
    for done in queue:
        if done == finish:
            order = []
            while (previous := predecessors[done]) is not None:
                order.append((done ^ previous).bit_length()-1)
                done = previous
            return order[::-1], ()
        for nxt in following[done]:
            if nxt in predecessors:
                continue
            clique = cliques[nxt]
            if clique not in allowed:
                blocked.add(clique)
                continue
            predecessors[nxt] = done
            queue.append(nxt)
    minimal = []
    for c in sorted(blocked, key=lambda c: (c.bit_count(),c)):
        if not any(subset(b,c) for b in minimal):
            minimal.append(c)
    return None, minimal


def search(pg, life, regions, band, tier_count, cap, seconds, label):
    deadline = monotonic() + seconds
    n, _, _, reads, _, _ = life
    identity = tuple(range(len(pg.ops)))
    graphs = [graph(pg,life,a,b,band) for a,b in regions]
    fixed = maximal([c for gap,c in enumerate(cuts(pg,identity)) if
                     not any(a < gap < b for a,b in regions)]
                    + [cl for g in graphs for cl in g[2]])
    all_cliques = set.union(*(set(g[1].values()) for g in graphs))
    print("graph", [len(g[1]) for g in graphs], "fixed",len(fixed),
          "cliques",len(all_cliques),flush=True)

    model = cp_model.CpModel()
    x = [[model.new_bool_var(f"v{v}_{t}") for t in range(1,tier_count+1)]
         for v in range(n)]
    for labels in x:
        model.add_exactly_one(labels)
    model.add(sum(w*t*x[v][t-1] for v,w in enumerate(reads)
                  for t in range(1,tier_count+1)) <= cap)

    def limits(clique, trigger=None):
        values = list(ssa_ids(clique))
        for t in range(1,tier_count+1):
            if len(values) > 2*t-1:
                row = model.add(sum(x[v][t-1] for v in values) <= 2*t-1)
                if trigger is not None:
                    row.only_enforce_if(trigger)

    for clique in fixed:
        limits(clique)
    if not install_bound(model,x,reads,fixed,tier_count,cap):
        print("status DUAL_INFEASIBLE",flush=True)
        return
    clauses = {}
    sizes = Counter()
    attempts = 0
    while monotonic() < deadline:
        solver = cp_model.CpSolver()
        solver.parameters.num_workers = 2
        solver.parameters.random_seed = 251
        solver.parameters.max_time_in_seconds = max(0.01,deadline-monotonic())
        status = solver.solve(model)
        if status not in (cp_model.FEASIBLE, cp_model.OPTIMAL):
            print("status",solver.status_name(status),"rounds",attempts,
                  "clause_sizes",dict(sizes),flush=True)
            return
        attempts += 1
        tiers = [next(t for t in range(1,tier_count+1)
                      if solver.boolean_value(x[v][t-1])) for v in range(n)]
        tier_masks = [mask(v for v in range(n) if tiers[v] == t)
                      for t in range(1,tier_count+1)]
        allowed = {clique for clique in all_cliques if
                   all((clique & tm).bit_count() <= 2*t-1
                       for t,tm in enumerate(tier_masks,1))}
        order = list(identity)
        failed = False
        for (a,b),g in zip(regions, graphs):
            path, blocked = ready_path(g,allowed)
            if path is not None:
                order[a:b] = [a+j for j in path]
                continue
            failed = True
            assert blocked
            alternatives = []
            for clique in blocked:
                if clique not in clauses:
                    clauses[clique] = model.new_bool_var(f"clique_{len(clauses)}")
                    limits(clique,clauses[clique])
                alternatives.append(clauses[clique])
            model.add_bool_or(alternatives)
            sizes[len(alternatives)] += 1

        if not failed:
            q = ea.canonicalize_ssa(ea.SSAProgram([pg.ops[i] for i in order],pg.outputs))
            assigned = tiers[:32]+[tiers[pg.ops[i].dest] for i in order]
            n,b,e,r,*_ = ea.extract_liveness_and_cliques(q)
            ir = ea.emit_ir_from_ssa(q,ea.color_tiers_fast(n,b,e,r,assigned))
            score = ea.verify_and_score_ir(ir)
            assert score <= cap
            print("score",score,"rounds",attempts,"clause_sizes",dict(sizes),flush=True)
            (WORK/f"{label}_best.ir").write_text(ir)
            (WORK/f"{label}_order.txt").write_text(repr(order)+"\n")
            return
    print("status TIME_LIMIT","rounds",attempts,"clause_sizes",dict(sizes),flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--anchor", type=Path, default=WORK/"control.ir")
    ap.add_argument("--windows", required=True)
    ap.add_argument("--band", type=int, default=4)
    ap.add_argument("--limit", type=float, default=20)
    ap.add_argument("--tier", type=int, default=7)
    ap.add_argument("--cap", type=int, default=664)
    ap.add_argument("--label", default="cutset")
    args = ap.parse_args()
    pg, _ = ea.parse_ir_to_ssa(args.anchor.read_text())
    regions = sorted(tuple(map(int,w.split(":"))) for w in args.windows.split(","))
    assert all(a[1] <= b[0] for a,b in zip(regions,regions[1:]))
    search(pg,ea.extract_liveness_and_cliques(pg),regions,args.band,args.tier,
           args.cap,args.limit,args.label)


if __name__ == "__main__":
    main()
