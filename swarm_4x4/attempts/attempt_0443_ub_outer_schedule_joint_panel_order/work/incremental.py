"""Incremental pseudo-Boolean tier master with ready-frontier separation."""
import argparse
from collections import Counter
from math import gcd
from pathlib import Path
import time

import z3

from core_search import blockers, core
from exchange import build
from profile_dp import WORK, Window, bits, ea, profile_path


def make_solver(model):
    solver = z3.SolverFor("QF_FD")
    solver.set(random_seed=443)
    variables = [z3.Bool(v.name) for v in model.proto.variables]

    def at_most(lits, cap):
        offset = 0
        positive = []
        for lit, weight in lits:
            if weight < 0:
                offset -= weight
                positive.append((z3.Not(lit),-weight))
            elif weight:
                positive.append((lit,weight))
        cap += offset
        if cap < 0:
            return z3.BoolVal(False)
        if cap >= sum(w for _,w in positive):
            return z3.BoolVal(True)
        scale = gcd(*(w for _,w in positive))
        return z3.PbLe([(lit,w//scale) for lit,w in positive],cap//scale)

    for rule in model.proto.constraints:
        if rule.has_exactly_one():
            group = [variables[i] for i in rule.exactly_one.literals]
            solver.add(z3.PbEq([(lit,1) for lit in group],1) if group else z3.BoolVal(False))
        elif rule.has_linear():
            data = rule.linear
            lo,hi = data.domain
            lits = [(variables[i],c) for i,c in zip(data.vars,data.coeffs)]
            if hi < 2**63-1:
                solver.add(at_most(lits,hi))
            if lo > -2**63:
                solver.add(at_most([(lit,-w) for lit,w in lits],-lo))
        elif rule.has_bool_or():
            solver.add(z3.Or(*[variables[i] if i >= 0 else z3.Not(variables[~i])
                               for i in rule.bool_or.literals]))
        else:
            raise ValueError(rule)
    return solver,variables


def learn_rows(solver, variables, flags, choices, graph, tiers):
    masks = [(t,sum(1<<v for v,k in enumerate(tiers) if k == t)) for t in sorted(set(tiers))]
    failed = blockers(graph,masks)
    if failed is None:
        return False
    terms = []
    for live in failed:
        rows = []
        for t,mask in masks:
            if (live & mask).bit_count() <= 2*t-1:
                continue
            values = tuple(v for v in bits(live) if t in choices[v])
            key = t,values
            if key not in flags:
                flag = z3.Bool(f"fits_{len(flags)}")
                solver.add(flag == z3.PbLe([(variables[choices[v][t].index],1)
                                            for v in values],2*t-1))
                flags[key] = flag
            rows.append(flags[key])
        terms.append(z3.And(*rows))
    solver.add(z3.Or(*terms))
    return True


def solve(args):
    args.dual = True
    anchor = args.anchor.read_text()
    pg,addr = ea.parse_ir_to_ssa(anchor)
    assert ea.verify_and_score_ir(anchor) == 665
    base = [ea.addr_cost(addr[v]) for v in range(len(addr))]
    windows = [Window(pg,*map(int,item.split(":"))) for item in args.windows.split(",")]
    assert all(a.right <= b.left for a,b in zip(windows,windows[1:]))
    graphs = [win.graph(args.nodes) for win in windows]
    if any(graph is None for graph in graphs):
        print("GRAPH CAPPED",flush=True)
        return
    peak = max(row.bit_count() for graph in graphs for layer in graph[0] for row in layer.values())
    peak = max(peak,ea.extract_liveness_and_cliques(pg)[-1])
    print("graphs",[len(g[1])+1 for g in graphs],"peak",peak,flush=True)
    master,choices = build(args,pg,base,windows,graphs)
    if master is None:
        print("DUAL_INFEASIBLE",flush=True)
        return
    solver,variables = make_solver(master)
    start = time.monotonic()
    counts = Counter()
    flags = {}
    status = z3.unknown
    while time.monotonic()-start < args.seconds:
        solver.set(timeout=max(1,int(1000*(args.seconds-(time.monotonic()-start)))))
        status = solver.check()
        if status != z3.sat:
            break
        model = solver.model()
        tiers = [next(t for t,b in domain.items()
                      if z3.is_true(model.eval(variables[b.index],model_completion=True)))
                 for domain in choices]
        counts["profiles"] += 1
        for j,graph in enumerate(graphs):
            if args.mode == "rows":
                if not learn_rows(solver,variables,flags,choices,graph,tiers):
                    continue
            else:
                conflict = core(graph,tiers)
                if conflict is None:
                    continue
                solver.add(z3.Or(*[z3.Not(variables[choices[v][t].index]) for v,t in conflict]))
            counts[f"blocked{j}"] += 1
            break
        else:
            order = list(range(len(pg.ops)))
            for win,graph in zip(windows,graphs):
                label = profile_path(graph,tiers,[1]*len(tiers))
                assert label is not None
                order[win.left:win.right] = [win.left+i for i in label[2]]
            ops = [pg.ops[i] for i in order]
            reordered = ea.canonicalize_ssa(ea.SSAProgram(ops,pg.outputs))
            n,birth,end,reads,_,_ = ea.extract_liveness_and_cliques(reordered)
            physical = ea.color_tiers_fast(n,birth,end,reads,tiers[:32]+[tiers[op.dest] for op in ops])
            ir = ea.emit_ir_from_ssa(reordered,physical)
            score = ea.verify_and_score_ir(ir)
            assert score <= args.cap
            args.output.write_text(ir)
            print("witness",score,sum(e-b for b,e in zip(birth,end)),order,flush=True)
            break
        if counts["profiles"] % 100 == 0:
            print("progress",dict(counts),"rows",len(flags),
                  "seconds",round(time.monotonic()-start,2),flush=True)
    print("status",status,dict(counts),"rows",len(flags),
          "seconds",round(time.monotonic()-start,2),flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("windows")
    parser.add_argument("--anchor",type=Path,default=WORK/"control.ir")
    parser.add_argument("--output",type=Path,default=WORK/"incremental.ir")
    parser.add_argument("--nodes",type=int,default=180000)
    parser.add_argument("--cap",type=int,default=664)
    parser.add_argument("--radius",type=int,default=169)
    parser.add_argument("--step",type=int,default=23)
    parser.add_argument("--tiers",type=int,default=23)
    parser.add_argument("--seconds",type=float,default=90)
    parser.add_argument("--mode",choices=["cores","rows"],default="cores")
    solve(parser.parse_args())
