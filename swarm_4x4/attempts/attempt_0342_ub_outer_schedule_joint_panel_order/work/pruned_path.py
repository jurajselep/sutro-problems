"""Use integer assignment bounds to prune a single-seam schedule graph."""
import argparse
import time
import numpy as np
from scipy.optimize import linear_sum_assignment
from ortools.sat.python import cp_model

import probe
from separator import live_graph, values, install_bound
from storage_dual import priced_bound


def run(args):
    start = time.monotonic()
    lo,hi = args.window
    left,right = probe.panels[args.seam:args.seam+2]
    tags = [tag for tag,users in probe.uses.items()
            if sum(probe.ops[i].code == 'mul' for i in users) == 4]
    if args.target:
        tags = [tuple([args.target[0],*map(int,args.target[1:])])]
    root,layer,edges,live,fixed,peak,reads = live_graph(
        lo,hi,left,right,args.before,tags,args.gain,2)
    print('GRAPH',args.seam,args.window,args.cap,[len(row) for row in layer],flush=True)
    if not layer[0]:
        print('INFEASIBLE no eligible orders',flush=True)
        return
    tiers = (peak+2)//2
    scale = 1024
    estimate,excess,_ = priced_bound(reads,fixed,tiers,scale)
    slack = args.cap * scale - estimate

    # A clique uses distinct physical slots. Reduced costs are integral and
    # all omitted fixed-price capacity slacks are nonnegative.
    expanded = np.repeat(np.array(excess,dtype=np.int64),[2*t+1 for t in range(tiers)],axis=1)
    floors = {}
    for clique in sorted(set(live.values())):
        rows = expanded[list(values(clique)),:]
        row,col = linear_sum_assignment(rows)
        floors[clique] = int(rows[row,col].sum())
    for d,row in enumerate(layer):
        layer[d] = {node for node in row if floors[live[node[0]]] <= slack}
    for d in range(len(layer)-2,-1,-1):
        for node in layer[d]:
            edges[node] = [child for child in edges[node] if child in layer[d+1]]
        layer[d] = {node for node in layer[d] if edges[node]}
    for d in range(1,len(layer)):
        layer[d] = {child for node in layer[d-1] for child in edges[node]}
    print('PRUNED',estimate,'slack',slack,[len(row) for row in layer],flush=True)
    if not layer[0]:
        print('INFEASIBLE by integer matching',flush=True)
        return

    model = cp_model.CpModel()
    x = {v:[model.new_bool_var(f'x{v}_{t}') for t in range(tiers)]
         for v in range(len(reads))}
    for row in x.values():
        model.add_exactly_one(row)
    score = sum(w*(t+1)*x[v][t] for v,w in enumerate(reads) for t in range(tiers))
    model.add(score <= args.cap)
    if not install_bound(model,x,reads,fixed,tiers,args.cap):
        print('INFEASIBLE outside bounds',flush=True)
        return
    for cl in fixed:
        for t in range(min(tiers,cl.bit_count()//2)):
            model.add(sum(x[v][t] for v in values(cl))<=2*t+1)

    selected = {s:model.new_bool_var(f's{d}_{i}')
                for d,row in enumerate(layer) for i,s in enumerate(sorted(row))}
    enables = {}
    for depth,row in enumerate(layer):
        model.add_exactly_one(selected[s] for s in row)
        for node in sorted(row):
            if depth < hi-lo:
                model.add_bool_or([selected[node].Not(),*(selected[s] for s in edges[node])])
            cl = live[node[0]]
            if any(cl & f == cl for f in fixed):
                continue
            if cl not in enables:
                enabled = model.new_bool_var(f'cl{cl}')
                enables[cl] = enabled
                for t in range(min(tiers,cl.bit_count()//2)):
                    model.add(sum(x[v][t] for v in values(cl))<=2*t+1).only_enforce_if(enabled)
            model.add_implication(selected[node],enables[cl])

    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 342
    solver.parameters.max_time_in_seconds = max(.1,args.seconds-(time.monotonic()-start))
    status = solver.solve(model)
    print('STATUS',solver.status_name(status),'branches',solver.num_branches,'cliques',len(enables),flush=True)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return
    masks = [next(st[0] for st in row if solver.value(selected[st])) for row in layer]
    order = (probe.identity[:lo]+tuple(lo+(a^b).bit_length()-1 for a,b in zip(masks,masks[1:]))
             +probe.identity[hi:])
    assert probe.release(order)
    assert all(order.index(d)<order.index(i) for i in order for d in probe.deps[i])
    p = probe.trace(order)
    n,b,e,w,*_ = probe.a.extract_liveness_and_cliques(p)
    assigned = [next(t+1 for t,val in enumerate(x[v]) if solver.value(val))
                for v in [*range(32),*(probe.ops[i].dest for i in order)]]
    ir = probe.a.emit_ir_from_ssa(p,probe.a.color_tiers_fast(n,b,e,w,assigned))
    assert probe.a.verify_and_score_ir(ir) == solver.value(score)
    label = f'path-{args.seam}-{args.cap}'
    (probe.WORK/f'{label}.ir').write_text(ir)
    (probe.WORK/f'{label}.order').write_text(' '.join(map(str,order))+'\n')
    print('WITNESS',solver.value(score),probe.release(order),flush=True)


if __name__ == '__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('seam',type=int)
    ap.add_argument('--window',type=int,nargs=2,required=True)
    ap.add_argument('--target',nargs=3)
    ap.add_argument('--before',type=int,nargs=2,action='append',default=[])
    ap.add_argument('--gain',type=int,default=1)
    ap.add_argument('--cap',type=int,default=664)
    ap.add_argument('--seconds',type=float,default=45)
    run(ap.parse_args())
