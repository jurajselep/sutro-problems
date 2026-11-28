"""Learn assignment clauses from tier-capacity cuts in the ready-frontier DP."""
import argparse
from collections import Counter
from pathlib import Path
import time

from ortools.sat.python import cp_model
from profile_dp import WORK, Window, bits, ea
from exchange import build, Enumerate


def blockers(graph, masks):
    """All overfull states adjacent to reachable states under the given tiers."""
    layers, edges = graph
    reach = {0}
    bad = set()
    for layer in layers[1:]:
        candidates = {target for curr in reach for _,target in edges[curr]}
        reach = set()
        for target in candidates:
            live = layer[target]
            if any((live&mask).bit_count() > 2*t-1 for t,mask in masks):
                bad.add(live)
            else:
                reach.add(target)
        if not reach:
            return bad
    return None


def core(graph, tiers):
    masks = [(t,sum(1 << v for v,k in enumerate(tiers) if k == t))
             for t in sorted(set(tiers))]
    failed = blockers(graph,masks)
    if failed is None:
        return None
    rows = [tuple((t,row&mask) for t,mask in masks if (row&mask).bit_count() > 2*t-1)
            for row in sorted(failed)]
    # This frontier separates entry and exit. A placement core must keep
    # at least one overfull tier at every cut state in the separator.
    frequency = Counter((v,t) for row in rows for t,mask in row for v in bits(mask))
    selected = [0] * (max(tiers)+1)
    for row in sorted(rows, key=len):
        if any((selected[t]&mask).bit_count() >= 2*t for t,mask in row):
            continue
        options = []
        for t,mask in row:
            need = 2*t - (selected[t]&mask).bit_count()
            added = sorted(bits(mask & ~selected[t]),key=lambda v:(-frequency[v,t],v))[:need]
            options.append((need,-sum(frequency[v,t] for v in added),t,added))
        _,_,t,added = min(options)
        for v in added:
            selected[t] |= 1 << v
    for v,t in sorted(frequency,key=lambda item:frequency[item]):
        if not selected[t] >> v & 1:
            continue
        selected[t] ^= 1 << v
        if any(not any((selected[k]&mask).bit_count() >= 2*k for k,mask in row)
               for row in rows if any(k==t and mask >> v & 1 for k,mask in row)):
            selected[t] |= 1 << v
    return tuple((v,t) for t,mask in enumerate(selected) for v in bits(mask))


class Batch(Enumerate):
    def __init__(self, args, choices, windows, graphs, pg):
        super().__init__(args,choices,windows,graphs,pg)
        self.cores = set()
        self.batch_seen = 0

    def on_solution_callback(self):
        tiers = [next(t for t,b in domain.items() if self.value(b)) for domain in self.choices]
        for j,graph in enumerate(self.graphs):
            conflict = core(graph,tiers)
            if conflict is not None:
                self.stats[f"blocked{j}"] += 1
                self.cores.add(conflict)
                break
        else:
            super().on_solution_callback()
            if self.best[0] < 665:
                return
            # A cap-665 calibration can revisit the same order with other tiers.
            self.cores.add(tuple(enumerate(tiers)))
        self.batch_seen += 1
        if self.batch_seen >= self.args.batch:
            self.stop_search()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("windows")
    parser.add_argument("--anchor",type=Path,default=WORK/"control.ir")
    parser.add_argument("--output",type=Path,default=WORK/"core.ir")
    parser.add_argument("--nodes",type=int,default=180000)
    parser.add_argument("--cap",type=int,default=664)
    parser.add_argument("--radius",type=int,default=169)
    parser.add_argument("--step",type=int,default=23)
    parser.add_argument("--tiers",type=int,default=23)
    parser.add_argument("--seconds",type=float,default=85)
    parser.add_argument("--batch",type=int,default=35)
    args = parser.parse_args()
    args.dual = True
    pg,addr = ea.parse_ir_to_ssa(args.anchor.read_text())
    tiers = [ea.addr_cost(addr[v]) for v in range(len(addr))]
    assert ea.verify_and_score_ir(args.anchor.read_text()) == 665
    windows = [Window(pg,*map(int,item.split(":"))) for item in args.windows.split(",")]
    assert all(a.right <= b.left for a,b in zip(windows,windows[1:]))
    graphs = [win.graph(args.nodes) for win in windows]
    if any(graph is None for graph in graphs):
        print("GRAPH CAPPED")
        return
    peak = max(row.bit_count() for graph in graphs for layer in graph[0] for row in layer.values())
    peak = max(peak, ea.extract_liveness_and_cliques(pg)[-1])
    print("graphs",[len(g[1])+1 for g in graphs],"peak",peak,flush=True)
    model,choices = build(args,pg,tiers,windows,graphs)
    if model is None:
        print("DUAL_INFEASIBLE")
        return
    callback = Batch(args,choices,windows,graphs,pg)
    since = time.monotonic()
    learned = Counter()
    while time.monotonic()-since < args.seconds:
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = max(.02,args.seconds-(time.monotonic()-since))
        solver.parameters.enumerate_all_solutions = True
        solver.parameters.random_seed = 443
        callback.batch_seen = 0
        callback.cores.clear()
        status = solver.solve(model,callback)
        for conflict in sorted(callback.cores):
            model.add_bool_or([choices[v][t].negated() for v,t in conflict])
            learned[len(conflict)] += 1
        tag = solver.status_name(status)
        print(tag,dict(callback.stats),"cores",dict(sorted(learned.items())),
              "s",round(time.monotonic()-since,2),flush=True)
        if (status in (cp_model.OPTIMAL,cp_model.INFEASIBLE,cp_model.UNKNOWN)
                or callback.best[0] < 665):
            break


if __name__ == "__main__":
    main()
