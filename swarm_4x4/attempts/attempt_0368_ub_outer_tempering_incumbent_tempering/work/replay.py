"""Rebuild selected and timed-out witnesses from the recorded configurations."""
import ast
import sys

from bounds import forced_cliques, input_charge, price_bound
from laderman import (HERE, DECODE, FORMS, build, emit_ir_from_ssa,
                      extract_liveness_and_cliques, packed_decoder, solve_tier_exact,
                      synthesize, verify_and_score_ir)


def recipe(mode):
    if mode not in ("compact","packed"):
        return None
    decoder = packed_decoder if mode=="packed" else synthesize
    return tuple(result[0] for result in (
        synthesize([left for left,_ in FORMS]),
        synthesize([right for _,right in FORMS]),
        decoder([tuple(i+1 for i,_ in eq) for eq in DECODE]),
    ))


def main(mode, action):
    compact = recipe(mode)
    if action=="best":
        cases = [ast.literal_eval((HERE/f"{mode}-best.txt").read_text())]
    else:
        cases = [ast.literal_eval(row.split(" ",4)[4])
                 for row in (HERE/f"{mode}.log").read_text().splitlines()
                 if row.startswith("trial ") and
                 (action=="scope" or row.split(" ",4)[3]=="False")]
    lower_bounds = []
    dag_bounds = []
    route_bounds = []
    for rows,cols,inners,factored,placement,routing,reduction,cse in cases:
        trace = build(rows,cols,inners,factored=factored,placement=placement,
                      routing=routing,reduction=reduction,cse=cse,compact=compact)
        _,_,_,weights,cliques,_ = extract_liveness_and_cliques(trace)
        lo = price_bound(weights,cliques)
        lower_bounds.append(lo)
        if action=="scope":
            dag = price_bound(weights,forced_cliques(trace,cliques))
            route = input_charge(trace,True)
            dag_bounds.append(dag)
            route_bounds.append(route)
            print(f"{mode} configuration {len(dag_bounds)}: trace {lo}, DAG {dag}, copy-independent {route}",
                  flush=True)
        if action=="best":
            assignment, score, exact = solve_tier_exact(trace,time_limit=10)
            assert exact
            ir = emit_ir_from_ssa(trace,assignment)
            assert verify_and_score_ir(ir)==score
            (HERE/f"{mode}-replay.ir").write_text(ir)
            print(f"{mode} replay score {score} with unrestricted lower bound {lo}")
    if action=="scope":
        for name, bounds in [("trace",lower_bounds),("DAG",dag_bounds),("copy-independent",route_bounds)]:
            print(f"{mode} {name} min {min(bounds)}, max {max(bounds)}, "
                  f"exclude 664 in {sum(b>664 for b in bounds)}/{len(bounds)}")
    if action=="timeouts":
        print(f"{mode} all-tier lower bounds for {len(cases)} unfinished allocations: "
              f"{sorted(lower_bounds)}")


if __name__=="__main__":
    main(*sys.argv[1:])
