"""Compile small frontier DPs into one tier master with shared capacity rows."""
import argparse
from collections import defaultdict
from pathlib import Path

from ortools.sat.python import cp_model
from exchange import build
from profile_dp import WORK, Window, bits, ea


def solve(args):
    args.dual = True
    anchor = args.anchor.read_text()
    pg,addr = ea.parse_ir_to_ssa(anchor)
    assert ea.verify_and_score_ir(anchor) == 665
    base = [ea.addr_cost(addr[v]) for v in range(len(addr))]
    windows = [Window(pg,*map(int,item.split(":"))) for item in args.windows.split(",")]
    assert all(a.right <= b.left for a,b in zip(windows,windows[1:]))
    precedence = [tuple(map(int,item.split(":"))) for item in args.before]
    assert all(any(w.left <= a < w.right and w.left <= b < w.right for w in windows)
               for a,b in precedence)
    graphs = [w.graph(args.nodes,[(a,b) for a,b in precedence if w.left <= a < w.right])
              for w in windows]
    if any(graph is None for graph in graphs):
        print("GRAPH CAPPED",flush=True)
        return
    peak = max(row.bit_count() for graph in graphs for layer in graph[0] for row in layer.values())
    peak = max(peak,ea.extract_liveness_and_cliques(pg)[-1])
    print("graphs",[len(g[1])+1 for g in graphs],"peak",peak,flush=True)
    model,choices = build(args,pg,base,windows,graphs)
    if model is None:
        print("DUAL_INFEASIBLE",flush=True)
        return
    eligible = [sum(1 << v for v,domain in enumerate(choices) if t in domain)
                for t in range(args.tiers+1)]
    capacity_rows = defaultdict(list)
    history = []
    for window,(layers,edges) in zip(windows,graphs):
        flags = [{0:model.new_constant(1)}]
        for depth,live_states in enumerate(layers[1:],1):
            active = {s:model.new_bool_var(f"w{window.left}_d{depth}_s{s}")
                      for s in live_states}
            model.add_exactly_one(active.values())
            parents = defaultdict(list)
            for u,flag in flags[-1].items():
                next_flags = []
                for _,v in edges[u]:
                    parents[v].append(flag)
                    next_flags.append(active[v])
                model.add_bool_or([flag.negated(),*next_flags])
            for s,flag in active.items():
                model.add_bool_or([flag.negated(),*parents[s]])
                for t,mask in enumerate(eligible[1:],1):
                    row = live_states[s] & mask
                    if row.bit_count() > 2*t-1:
                        capacity_rows[t,row].append(flag)
            flags.append(active)
        history.append(flags)
    for (t,row),triggers in capacity_rows.items():
        active = model.new_bool_var("capacity_active")
        for trigger in triggers:
            model.add_implication(trigger,active)
        model.add(sum(choices[v][t] for v in bits(row)) <= 2*t-1).only_enforce_if(active)
    print("conditional capacity rows",len(capacity_rows),flush=True)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.num_search_workers = 2
    solver.parameters.random_seed = 443
    status = solver.solve(model)
    print("status",solver.status_name(status),"seconds",solver.wall_time,flush=True)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return
    tiers = [next(t for t,b in domain.items() if solver.value(b)) for domain in choices]
    order = list(range(len(pg.ops)))
    for win,flags in zip(windows,history):
        state = 0
        for depth,layer in enumerate(flags[1:]):
            nxt = next(s for s,f in layer.items() if solver.value(f))
            order[win.left+depth] = win.left+(nxt^state).bit_length()-1
            state = nxt
    ops = [pg.ops[i] for i in order]
    trace = ea.canonicalize_ssa(ea.SSAProgram(ops,pg.outputs))
    n,birth,end,reads,_,_ = ea.extract_liveness_and_cliques(trace)
    physical = ea.color_tiers_fast(n,birth,end,reads,tiers[:32]+[tiers[op.dest] for op in ops])
    ir = ea.emit_ir_from_ssa(trace,physical)
    score = ea.verify_and_score_ir(ir)
    assert score <= args.cap
    args.output.write_text(ir)
    print("witness",score,sum(e-b for b,e in zip(birth,end)),order,flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("windows")
    parser.add_argument("--before",action="append",default=[])
    parser.add_argument("--anchor",type=Path,default=WORK/"control.ir")
    parser.add_argument("--output",type=Path,default=WORK/"coupled.ir")
    parser.add_argument("--nodes",type=int,default=30000)
    parser.add_argument("--cap",type=int,default=664)
    parser.add_argument("--radius",type=int,default=169)
    parser.add_argument("--step",type=int,default=23)
    parser.add_argument("--tiers",type=int,default=23)
    parser.add_argument("--seconds",type=float,default=45)
    solve(parser.parse_args())
