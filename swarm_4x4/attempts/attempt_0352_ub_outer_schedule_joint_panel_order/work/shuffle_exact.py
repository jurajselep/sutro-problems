"""Certify connected shuffle families with a join of live-set and tier constraints."""
import argparse
from collections import Counter
from pathlib import Path
import random
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from ortools.sat.python import cp_model

from shuffle import Trace, WORK, mask, members

SCALE = 1_000_000
TIERS = 8

def maximal(cliques):
    result = []
    for cf in sorted(set(cliques),key=lambda m:(-m.bit_count(),m)):
        if not any(cf & old == cf for old in result):
            result.append(cf)
    return result

def connected_crossing(trace, done, depth, region, endpoint):
    old = ((1 << depth)-1) & region
    crossing = old ^ (done & region)
    if crossing.bit_count() < 2 or not (crossing >> endpoint & 1):
        return False
    reachable = 1 << endpoint
    while True:
        expanded = reachable
        for i in members(reachable):
            expanded |= trace.neighbors[i] & crossing
        if expanded == reachable:
            break
        reachable = expanded
    return reachable == crossing and 1 <= trace.boundary_at(crossing,depth).bit_count() <= 4

def build_graph(trace, region, p, q, endpoint, cut, radius, gain=1):
    gates = tuple(members(region))
    left = max(0,min(gates)-radius)
    right = min(trace.n,max(gates)+1+radius)
    if not left < cut < right:
        return None
    whole = (1 << right)-1
    start = (1 << left)-1
    rest = tuple(g for g in range(left,right) if not (region >> g & 1))
    layers = [{start:0}]
    edges = []
    for depth in range(left,right):
        adj = {}
        nxt = {}
        for state in layers[-1]:
            j = (state & ~region).bit_count()-left
            ready = list(members(region & ~state))
            if j < len(rest):
                ready.append(rest[j])
            successors = []
            for i in ready:
                if trace.pred[i] & ~state or (region >> i & 1 and abs(depth-i) > radius):
                    continue
                todo = state | (1 << i)
                if depth+1 == cut and not connected_crossing(trace,todo,cut,region,endpoint):
                    continue
                if todo not in nxt:
                    nxt[todo] = len(nxt)
                successors.append(todo)
            adj[state]=successors
        if not nxt:
            return None
        layers.append(nxt)
        edges.append(adj)
    assert list(layers[-1]) == [whole]
    for j in reversed(range(len(edges))):
        edges[j] = {state:[nxt for nxt in succ if nxt in layers[j+1]]
                    for state,succ in edges[j].items()}
        layers[j] = {state:k for k,state in enumerate(s for s in layers[j] if edges[j][s])}
    if not layers[0]:
        return None

    use_masks = [0]*len(trace.sem)
    for i,op in enumerate(trace.ops):
        for v in op.srcs:
            use_masks[v] |= 1 << i
    producers = [0 if v not in trace.prod else 1 << trace.prod[v] for v in trace.sem]
    live_layers = []
    for layer in layers:
        live_layers.append([
            mask(v for v,b in enumerate(producers)
                 if (not b or b & state) and (trace.out >> v & 1 or use_masks[v] & ~state))
            for state in layer
        ])
    target = trace.ops[p].dest
    outside_span = sum(bool(trace.live[g] >> target & 1)
                       for g in (*range(left),*range(right+1,trace.n+1)))
    return left,right,layers,edges,live_layers, q-p-gain-outside_span

class Allocation:
    def __init__(self, trace):
        self.V = len(trace.sem)
        reads = Counter(v for op in trace.ops for v in op.srcs)
        reads.update(trace.pg.outputs)
        self.cost = np.arange(1,TIERS+1,dtype=np.int64)[None,:] * np.array(
            [reads[v] for v in range(self.V)])[:,None]
        self.equalities = coo_matrix((np.ones(self.V*TIERS),
                          (np.repeat(np.arange(self.V),TIERS), np.arange(self.V*TIERS))),
                          shape=(self.V,self.V*TIERS)).tocsc()

    def floor(self, cliques):
        row,col,rhs = [],[],[]
        for cm in cliques:
            vv = list(members(cm))
            for t in range(TIERS-1):
                cap = 2*t+1
                if len(vv) <= cap:
                    break
                row.extend([len(rhs)]*len(vv))
                col.extend(v*TIERS+t for v in vv)
                rhs.append(cap)
        mat = coo_matrix((np.ones(len(row)),(row,col)),shape=(len(rhs),self.V*TIERS)).tocsc()
        sol = linprog(self.cost.ravel(), A_ub=mat, b_ub=rhs,
                      A_eq=self.equalities,b_eq=np.ones(self.V),bounds=(0,None),method='highs')
        assert sol.success
        price = np.rint(np.maximum(0,-sol.ineqlin.marginals)*SCALE).astype(np.int64)
        penalized = self.cost.ravel()*SCALE
        np.add.at(penalized, col,price[row])
        penalized = penalized.reshape(self.V,TIERS)
        minimum = penalized.min(axis=1)
        dual = int(minimum.sum()-price@rhs)
        return (dual+SCALE-1)//SCALE, (sol.x.reshape(self.V,TIERS),
                                        penalized-minimum[:,None],dual)

    def solve(self, trace, graph, p, mandatory, priced, cutoff, seconds):
        left,right,layers,edges,live_layers,limit = graph
        model = cp_model.CpModel()
        x = [[model.new_bool_var(f'v{v}t{t+1}') for t in range(TIERS)]
             for v in range(self.V)]
        hint, reduced, dual = priced
        slack = cutoff*SCALE-dual
        for v,row in enumerate(x):
            model.add_exactly_one(row)
            model.add_hint(row[int(np.argmax(hint[v]))],1)
            for t,choose in enumerate(row):
                if int(reduced[v,t]) > slack:
                    model.add(choose == 0)
        model.add(sum(int(self.cost[v,t])*x[v][t] for v in range(self.V)
                      for t in range(TIERS)) <= cutoff)
        def capacity(live, guard):
            vv = list(members(live))
            for t in range(TIERS-1):
                cap = 2*t+1
                if len(vv) > cap:
                    row = model.add(sum(x[v][t] for v in vv) <= cap)
                    if guard is not None:
                        row.only_enforce_if(guard)
        for clq in mandatory:
            capacity(clq,None)
        variables = [model.new_int_var(0,len(layer)-1,f'g{j}') for j,layer in enumerate(layers)]
        for j,adj in enumerate(edges):
            allowed = [(k,layers[j+1][nxt]) for state,k in layers[j].items() for nxt in adj[state]]
            model.add_allowed_assignments(variables[j:j+2],allowed)
        guards = {}
        target = 1 << trace.ops[p].dest
        span = []
        for j,cliques in enumerate(live_layers):
            choices = [bool(live & target) for live in cliques]
            if all(choices):
                limit -= 1
            elif any(choices):
                present = model.new_bool_var(f'span{j}')
                model.add_element(variables[j],list(map(int,choices)),present)
                span.append(present)
            for k,live in enumerate(cliques):
                if any(live & clq == live for clq in mandatory):
                    continue
                if live not in guards:
                    guards[live] = model.new_bool_var(f'live{len(guards)}')
                    capacity(live,guards[live])
                model.add(variables[j] != k).only_enforce_if(~guards[live])
        model.add(sum(span) <= limit)
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = seconds
        solver.parameters.num_workers = 1
        solver.parameters.random_seed = 352
        status = solver.solve(model)
        name = solver.status_name(status)
        if status not in [cp_model.FEASIBLE,cp_model.OPTIMAL]:
            return name, None
        states = [list(layer)[solver.value(var)] for layer,var in zip(layers,variables)]
        middle = tuple((a^b).bit_length()-1 for a,b in zip(states,states[1:]))
        return name, trace.order[:left]+middle+trace.order[right:]

def mandatory_cliques(trace, graph):
    left,right,layers,edges,live_layers,_ = graph
    outside = trace.live[:left] + trace.live[right+1:]
    must = []
    for cliques in live_layers:
        same = cliques[0]
        for clique in cliques[1:]:
            same &= clique
        must.append(same)
    # Every gate occurs exactly once. Intersect the live cuts immediately
    # before (and after) its competing edges, even when they have different depths.
    before, after = {}, {}
    for j,adj in enumerate(edges):
        for state,k in layers[j].items():
            for successor in adj[state]:
                gate = (state^successor).bit_length()-1
                old = live_layers[j][k]
                new = live_layers[j+1][layers[j+1][successor]]
                before[gate] = before.get(gate,old) & old
                after[gate] = after.get(gate,new) & new
    return maximal(outside + must + list(before.values()) + list(after.values()))
    

def check(trace, alloc, region, p,q,endpoint,cut,radius,score,seconds,gain):
    graph = build_graph(trace,region,p,q,endpoint,cut,radius,gain)
    if graph is None:
        return 'EMPTY', None, 0, None
    cliques = mandatory_cliques(trace,graph)
    live_layers = graph[4]
    floor, hint = alloc.floor(cliques)
    states = sum(map(len,live_layers))
    if floor > score:
        return 'PRICED',floor,states,None
    result,order = alloc.solve(trace,graph,p,cliques,hint,score,seconds)
    return result,floor,states,order

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--anchor',type=Path,default=WORK/'control.ir')
    parser.add_argument('--regions',type=Path)
    parser.add_argument('--tag',default='joint')
    parser.add_argument('--radius',type=int,default=18)
    parser.add_argument('--seconds',type=float,default=2)
    parser.add_argument('--count',type=int,default=80)
    parser.add_argument('--score',type=int,default=664)
    parser.add_argument('--gain',type=int,default=1)
    parser.add_argument('--budget',type=float,default=120)
    parser.add_argument('--seed',type=int,default=352)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    trace = Trace(args.anchor.read_text())
    alloc = Allocation(trace)
    if args.regions:
        import json
        seeds = json.loads(args.regions.read_text())
        requests = [(mask(d['region']),*d['target'],d['endpoint'],d['cut']) for d in seeds]
    else:
        requests = []
        for p,q in trace.targets:
            for endpoint,other,sign in [(p,q,1),(q,p,-1)]:
                for r in trace.regions(endpoint,other,rng,8,6,args.radius):
                    for shift in (1,2,4,6):
                        cut = endpoint+shift if sign==1 else endpoint-shift+1
                        if 1 <= trace.boundary_at(r,cut).bit_count() <= 4:
                            requests.append((r,p,q,endpoint,cut))
        rng.shuffle(requests)
    counts = Counter()
    best = (999,0)
    started = time.monotonic()
    for r,p,q,endpoint,cut in requests[:args.count]:
        if time.monotonic()-started > args.budget:
            break
        status,floor,states,order = check(trace,alloc,r,p,q,endpoint,cut,args.radius,args.score,args.seconds,args.gain)
        counts[status] += 1
        print(list(members(r)),(p,q),endpoint,cut,status,floor,states,flush=True)
        if order:
            exact,ir,tiers = trace.exact(order,True)
            new_span = order.index(q)-order.index(p)
            print('replay',exact,'span',q-p,'->',new_span,flush=True)
            if exact is not None and (exact,new_span-(q-p)) < best:
                import json
                best = exact,new_span-(q-p)
                region = list(members(r))
                crossing = [i for i in region if (i<cut) != (order.index(i)<cut)]
                detail = dict(score=exact,order=order,tiers=tiers,region=region,
                              target=[p,q],span=new_span,gain=q-p-new_span,cut=cut,
                              crossed=crossing,separator=list(members(trace.boundary_at(mask(crossing),cut))))
                (WORK/f'{args.tag}.ir').write_text(ir)
                (WORK/f'{args.tag}.json').write_text(json.dumps(detail,indent=2)+'\n')
    print('counts',dict(counts),flush=True)

if __name__ == '__main__':
    main()
