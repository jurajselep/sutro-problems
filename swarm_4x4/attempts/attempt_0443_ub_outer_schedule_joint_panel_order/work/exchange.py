"""Enumerate sparse tier exchanges shared by a collection of fixed-boundary DPs."""
import argparse
from collections import Counter
from pathlib import Path
import sys

from ortools.sat.python import cp_model
from profile_dp import SWARM, WORK, Window, bits, ea, profile_path

sys.path.insert(0, str(next(SWARM.glob("attempts/attempt_0316*/work"))))
from mandatory_graph import cliques
from pricing import price


def mandatory_rows(graph, size, n):
    """Every schedule visits each depth and executes each operation."""
    layers, edges = graph
    all_values = (1 << n) - 1
    before = [all_values] * size
    after = [all_values] * size
    rows = set()
    for layer, successors in zip(layers, layers[1:]):
        intersection = all_values
        for state, live in layer.items():
            intersection &= live
            for i, target in edges[state]:
                before[i] &= live
                after[i] &= successors[target]
        rows.add(intersection)
    return rows | set(before) | set(after)


def universal_cliques(windows, exterior, n):
    """Pair overlap is unavoidable when neither interval can finish first."""
    adjacency = [0] * n
    for cut in exterior:
        for v in bits(cut):
            adjacency[v] |= cut ^ (1 << v)
    for win in windows:
        ancestors = win.deps.copy()
        for i, direct in enumerate(win.deps):
            for p in bits(direct):
                ancestors[i] |= ancestors[p]
        successors = [0] * len(win.ops)
        for i, before in enumerate(ancestors):
            for p in bits(before):
                successors[p] |= 1 << i
        producer = {op.dest:i for i,op in enumerate(win.ops)}
        local = list(bits(win.entry | sum(1 << v for v in producer)))

        def may_finish_before(v, u):
            # Permit a last read of v in the same instruction that writes u.
            return (u in producer and not (win.exit >> v & 1)
                    and not (win.uses[v] & successors[producer[u]]))

        for i, v in enumerate(local):
            for u in local[i+1:]:
                if not (may_finish_before(v,u) or may_finish_before(u,v)):
                    adjacency[v] |= 1 << u
                    adjacency[u] |= 1 << v
    return set(cliques(adjacency))


def build(args, pg, tiers, windows, graphs):
    n, birth, end, reads, _, _ = ea.extract_liveness_and_cliques(pg)
    movable_depths = {d for w in windows for d in range(w.left+1,w.right)}
    rows = {sum(1 << v for v in range(n) if birth[v] <= d < end[v])
            for d in range(len(pg.ops)+1) if d not in movable_depths}
    if args.dual:
        rows |= universal_cliques(windows, rows, n)
    for win, graph in zip(windows, graphs):
        rows |= mandatory_rows(graph, len(win.ops), n)
    maximal = []
    for row in sorted(rows,key=int.bit_count,reverse=True):
        if not any(other & row == row for other in maximal):
            maximal.append(row)

    caps = list(range(1,2*args.tiers,2))
    floor, excess, prices = price(reads, {row:caps for row in maximal}) if args.dual else (0,None,[])
    slack = args.cap * 1024 - floor
    if args.dual:
        print("priced",floor/1024,"rows",len(prices),flush=True)
        if slack < 0:
            return None,None
    model = cp_model.CpModel()
    choices = [{t: model.new_bool_var(f"t_{v}_{t}")
                for t in range(max(1, base-args.step), min(args.tiers, base+args.step)+1)
                if excess is None or excess[v][t-1] <= slack}
               for v, base in enumerate(tiers)]
    for choice in choices:
        model.add_exactly_one(choice.values())
    changed = [choices[v][t].negated() if t in choices[v] else 1 for v,t in enumerate(tiers)]
    model.add(sum(changed) <= args.radius)
    model.add(sum(reads[v]*(t-tiers[v])*flag for v, choice in enumerate(choices)
                  for t,flag in choice.items()) <= args.cap-665)
    if excess is not None:
        terms = [excess[v][t-1]*flag for v, choice in enumerate(choices)
                 for t,flag in choice.items() if excess[v][t-1]]
        for row,t,capacity,weight in prices:
            load = sum(choices[v][t] for v in bits(row) if t in choices[v])
            terms.append(weight*(capacity-load))
            model.add(load >= capacity - slack//weight)
        model.add(sum(terms) <= slack)
    for row in maximal:
        for t in range(1,args.tiers+1):
            vars_here = [choices[v][t] for v in bits(row) if t in choices[v]]
            if len(vars_here) > 2*t-1:
                model.add(sum(vars_here) <= 2*t-1)
    print("rows",len(maximal),"fixed cuts",len(pg.ops)+1-len(movable_depths),flush=True)
    return model, choices


class Enumerate(cp_model.CpSolverSolutionCallback):
    def __init__(self, args, choices, windows, graphs, pg):
        super().__init__()
        self.args = args
        self.choices = choices
        self.windows = windows
        self.graphs = graphs
        self.pg = pg
        self.stats = Counter()
        self.best = (10**9,10**9)
        self.projections = []
        self.cache = [{} for _ in graphs]
        for layers,_ in graphs:
            always = next(iter(layers[0].values()))
            sometimes = 0
            for layer in layers:
                for live in layer.values():
                    always &= live
                    sometimes |= live
            self.projections.append((tuple(bits(always)),tuple(bits(sometimes ^ always))))
        self.orders = {tuple(range(len(pg.ops)))}

    def on_solution_callback(self):
        self.stats["profiles"] += 1
        tiers = [next(t for t,b in choices.items() if self.value(b)) for choices in self.choices]
        weights = [1] * len(tiers)
        order = list(range(len(self.pg.ops)))
        for j,(win,graph) in enumerate(zip(self.windows,self.graphs)):
            always, variable = self.projections[j]
            load = [0] * self.args.tiers
            for v in always:
                load[tiers[v]-1] += 1
            key = tuple(load),tuple(tiers[v] for v in variable)
            if key in self.cache[j]:
                self.stats["projection hits"] += 1
                label = self.cache[j][key]
            else:
                label = profile_path(graph,tiers,weights)
                self.cache[j][key] = label
            if label is None:
                self.stats[f"blocked{j}"] += 1
                return
            order[win.left:win.right] = [win.left+i for i in label[2]]
        self.stats["feasible"] += 1
        path = tuple(order)
        if path in self.orders:
            return
        self.orders.add(path)

        # Keep the original value IDs long enough to replay the actual profile.
        ops = [self.pg.ops[i] for i in order]
        reordered = ea.canonicalize_ssa(ea.SSAProgram(ops,self.pg.outputs))
        n,birth,end,reads,_,_ = ea.extract_liveness_and_cliques(reordered)
        physical = ea.color_tiers_fast(n,birth,end,reads,tiers[:32]+[tiers[op.dest] for op in ops])
        ir = ea.emit_ir_from_ssa(reordered,physical)
        score = ea.verify_and_score_ir(ir)
        assert score <= self.args.cap
        span = sum(e-b for b,e in zip(birth,end))
        self.stats[f"replay{score}"] += 1
        if (score,span) < self.best:
            self.best = score,span
            self.args.output.write_text(ir)
            print("witness",score,span,order,flush=True)
        if score < 665:
            self.stop_search()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("windows",help="Comma-separated half-open windows")
    parser.add_argument("--before",action="append",default=[])
    parser.add_argument("--anchor",type=Path,default=WORK/"control.ir")
    parser.add_argument("--output",type=Path,default=WORK/"exchange.ir")
    parser.add_argument("--nodes",type=int,default=70000)
    parser.add_argument("--cap",type=int,default=664)
    parser.add_argument("--radius",type=int,default=3)
    parser.add_argument("--step",type=int,default=1)
    parser.add_argument("--dual",action="store_true")
    parser.add_argument("--tiers",type=int,default=7)
    parser.add_argument("--seconds",type=float,default=30)
    args = parser.parse_args()
    pg, addr = ea.parse_ir_to_ssa(args.anchor.read_text())
    tiers = [ea.addr_cost(addr[v]) for v in range(len(addr))]
    assert ea.verify_and_score_ir(args.anchor.read_text()) == 665
    windows = [Window(pg,*map(int,item.split(":"))) for item in args.windows.split(",")]
    assert all(a.right <= b.left for a,b in zip(windows,windows[1:]))
    precedence = [tuple(map(int,item.split(":"))) for item in args.before]
    assert all(any(w.left <= a < w.right and w.left <= b < w.right for w in windows)
               for a,b in precedence)
    graphs = [w.graph(args.nodes,[(a,b) for a,b in precedence if w.left <= a < w.right])
              for w in windows]
    if any(g is None for g in graphs):
        print("GRAPH CAPPED",flush=True)
        return
    print("graphs",[len(g[1])+1 for g in graphs],flush=True)
    model,choices = build(args,pg,tiers,windows,graphs)
    if model is None:
        print("status DUAL_INFEASIBLE",flush=True)
        return
    scan = Enumerate(args,choices,windows,graphs,pg)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.enumerate_all_solutions = True
    solver.parameters.random_seed = 443
    status = solver.solve(model,scan)
    print("status",solver.status_name(status),dict(scan.stats),"distinct orders",
          len(scan.orders)-1,"branches",solver.num_branches,"seconds",solver.wall_time,flush=True)


if __name__ == "__main__":
    main()
