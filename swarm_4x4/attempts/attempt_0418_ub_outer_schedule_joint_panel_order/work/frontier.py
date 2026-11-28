"""Search a connected packet family with lazy cuts on tier assignments."""
import argparse
import ast
from collections import Counter
import json
import re
import time

from ortools.sat.python import cp_model
from slide import Trace, WORK, mask, members
from shuffle_exact import Allocation, SCALE, TIERS, build_graph, mandatory_cliques
from split_shuffles import subgraph


class Frontier:
    def __init__(self, trace, graph, target):
        self.left, self.right, layers, edges, self.live, self.limit = graph
        self.states = [list(layer) for layer in layers]
        self.next = [
            [[layers[d+1][v] for v in edges[d][u]] for u in layer]
            for d,layer in enumerate(self.states[:-1])
        ]
        self.weights = [[int(bool(live & target)) for live in row] for row in self.live]
        self.suffix = [[0]*len(layer) for layer in layers]
        for d in reversed(range(len(self.next))):
            for u,options in enumerate(self.next[d]):
                self.suffix[d][u] = min(self.weights[d+1][v]+self.suffix[d+1][v] for v in options)

    def path(self, tiers):
        bad = {}
        pending = {0:self.weights[0][0]}
        history = []
        for d,edges in enumerate(self.next):
            next_pending, parents = {}, {}
            for u,cost in pending.items():
                for v in edges[u]:
                    span = cost + self.weights[d+1][v]
                    if span+self.suffix[d+1][v] > self.limit or span >= next_pending.get(v, 999):
                        continue
                    live = self.live[d+1][v]
                    if live not in bad:
                        bad[live] = next((t for t,m in enumerate(tiers)
                                          if (live&m).bit_count()>2*t+1), None)
                    if bad[live] is not None:
                        continue
                    next_pending[v] = span
                    parents[v] = u
            pending = next_pending
            history.append(parents)
            if not pending:
                return None, {m:t for m,t in bad.items() if t is not None}
        reverse = [0]
        for parents in reversed(history):
            reverse.append(parents[reverse[-1]])
        route = [row[i] for row,i in zip(self.states,reversed(reverse))]
        return [(a^b).bit_length()-1 for a,b in zip(route,route[1:])], {}


def solve(trace, alloc, graph, p, cap, seconds):
    deadline = time.monotonic()+seconds
    mandatory = mandatory_cliques(trace,graph)
    floor, (hint,rc,dual) = alloc.floor(mandatory)
    if floor>cap:
        return 'PRICED',0,None
    model = cp_model.CpModel()
    masks = [mask(v for v in range(alloc.V) if rc[v,t] <= cap*SCALE-dual) for t in range(TIERS)]
    x = [[model.new_bool_var(f'x{v}_{t}') if masks[t]>>v&1 else model.new_constant(0)
          for t in range(TIERS)] for v in range(alloc.V)]
    for v,row in enumerate(x):
        model.add_exactly_one(row)
        for t,flag in enumerate(row):
            if masks[t]>>v&1:
                model.add_hint(flag, int(t==hint[v].argmax()))
    model.add(sum(int(alloc.cost[v,t])*x[v][t]
                  for t,m in enumerate(masks) for v in members(m)) <= cap)
    for clique in mandatory:
        for t,m in enumerate(masks[:-1]):
            relevant = clique&m
            if relevant.bit_count()>2*t+1:
                model.add(sum(x[v][t] for v in members(relevant)) <= 2*t+1)
    path = Frontier(trace,graph,trace.dest[p])
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 418
    capacities = {}
    rounds = 0
    while time.monotonic()<deadline:
        solver.parameters.max_time_in_seconds = max(.01,deadline-time.monotonic())
        status = solver.solve(model)
        if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
            return solver.status_name(status), rounds,None
        colors = [mask(v for v in members(m) if solver.value(x[v][t])) for t,m in enumerate(masks[:-1])]
        gates, blocked = path.path(colors)
        if gates is not None:
            order = (*trace.order[:path.left],*gates,*trace.order[path.right:])
            return 'WITNESS',rounds,order
        clause = set()
        for clique,t in blocked.items():
            # Keep only the currently overfull subset (rather than the whole live set).
            # Any path through this clique must break this subset's assignment.
            subset = tuple(list(members(clique&colors[t]))[:2*t+2])
            key = (t,subset)
            if key not in capacities:
                ok = model.new_bool_var(f'can{len(capacities)}')
                assigned = sum(x[v][t] for v in subset)
                model.add(assigned <= 2*t+1).only_enforce_if(ok)
                model.add(assigned == 2*t+2).only_enforce_if(~ok)
                capacities[key] = ok
            clause.add(capacities[key])
        model.add_bool_or(sorted(clause,key=lambda lit:lit.index))
        rounds += 1
    return 'TIMEOUT',rounds,None


def split_stages(trace, graph, endpoint, target):
    paired = [tuple(members(trace.pred[op])) for op in members(trace.pred[endpoint])
              if trace.ops[op].code == 'mul']
    stages = next((pair for pair in paired if len(pair)==2 and
                   all(trace.ops[op].code=='copy' for op in pair)), ())
    if not stages:
        return [(None,None,graph)]
    stage_bits = mask(stages)
    best = None
    for depth,layer in enumerate(graph[2]):
        groups = {}
        for state in layer:
            groups.setdefault(state&stage_bits,set()).add(state)
        if len(groups)<2:
            continue
        rank = (max(map(len,groups.values()))/len(layer),-len(groups),-len(layer),depth)
        if best is None or rank<best[0]:
            best = rank,groups
    if best is None:
        return [(None,None,graph)]
    (_,_,_,depth),groups = best
    return [(graph[0]+depth,tuple(members(present)),subgraph(graph,depth,states,target))
            for present,states in sorted(groups.items())]


def residual_cases():
    old = next(WORK.parents[2].glob('attempts/attempt_0352*/work'))
    tried, remaining = set(), []
    for line in (old/'split-two-stage.log').read_text().splitlines():
        match = re.match(r'^(\(.*?\)) (\(.*?\)) (\d+) (\d+) .* pending (\d+)$',line)
        if match:
            case = (ast.literal_eval(match[1]),*ast.literal_eval(match[2]),
                    int(match[3]),int(match[4]))
            tried.add(case)
            if int(match[5]):
                remaining.append(case)
    for line in (old/'two-stage.log').read_text().splitlines():
        match = re.match(r'^(\[.*?\]) (\(.*?\)) (\d+) (\d+) UNKNOWN ',line)
        if match:
            case = (tuple(ast.literal_eval(match[1])),*ast.literal_eval(match[2]),
                    int(match[3]),int(match[4]))
            if case not in tried:
                remaining.append(case)
    return remaining


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seconds',type=float,default=15.)
    ap.add_argument('--cap',type=int,default=664)
    ap.add_argument('--index',type=int,default=-1)
    ap.add_argument('--split-stages',action='store_true')
    ap.add_argument('--calibrate',action='store_true')
    args = ap.parse_args()
    trace = Trace((WORK/'control.ir').read_text())
    alloc = Allocation(trace)
    cases = residual_cases()[:4]
    if args.calibrate:
        cases = [((125,126),68,126,126,115),((106,107),74,107,107,100)]
    for index,(gates,p,q,endpoint,cut) in enumerate(cases):
        if args.index not in (-1,index):
            continue
        graph = build_graph(trace,mask(gates),p,q,endpoint,cut,18,1)
        if graph is None:
            print(index,'EMPTY',flush=True)
            continue
        pieces = split_stages(trace,graph,endpoint,trace.dest[p]) if args.split_stages else [(None,None,graph)]
        for part,(split_cut,stages,filtered) in enumerate(pieces):
            if filtered is None:
                print(index,split_cut,stages,'EMPTY',flush=True)
                continue
            result,n,order = solve(trace,alloc,filtered,p,args.cap,args.seconds)
            print(index,split_cut,stages,result,n,'states',sum(map(len,filtered[2])),flush=True)
            if order:
                cost,ir,_ = trace.exact(order,True)
                print('exact',cost, 'gain',q-p-order.index(q)+order.index(p),flush=True)
                if ir and cost <= args.cap:
                    crossed = [i for i in gates if (i<cut)!=(order.index(i)<cut)]
                    record = dict(order=order, target=[p,q],region=list(gates),crossed=crossed,
                                  cut=cut,separator=list(members(trace.boundary_at(mask(crossed),cut))),
                                  span=order.index(q)-order.index(p),score=cost)
                    (WORK/f'frontier-{args.cap}-{index}-{part}.ir').write_text(ir)
                    (WORK/f'frontier-{args.cap}-{index}-{part}.json').write_text(json.dumps(record)+'\n')

if __name__=='__main__':
    main()
