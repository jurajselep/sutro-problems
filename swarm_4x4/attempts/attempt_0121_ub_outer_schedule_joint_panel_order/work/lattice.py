"""Joint exact-tier feasibility over a stable separator weave."""
import argparse
from collections import Counter, defaultdict
from functools import reduce
import json
from operator import and_
import random
import time

from ortools.sat.python import cp_model

from separator import W, allocate, base, deps, ea, identity, n, ops, sem

nvalues, old_birth, old_end, reads, _, _ = ea.extract_liveness_and_cliques(base)
_, control_placement = ea.parse_ir_to_ssa((W/'control.ir').read_text())
output_set = set(base.outputs)
dependency_bits = [sum(1<<d for d in ds) for ds in deps]
op_read_bits = [sum(1<<v for v in set(op.srcs)) for op in ops]


def masks(gates):
    result = [0]
    for g in gates:
        result.append(result[-1] | (1<<g))
    return result


def used_suffix(gates):
    result = [0]
    for g in reversed(gates):
        result.append(result[-1] | op_read_bits[g])
    return result[::-1]


def solve(row, region, pad, seconds, cap, pinned, frontier):
    p, q, cut = (row[key] for key in ('partial', 'consumer', 'cut'))
    lo = max(0, min(cut,min(region))-pad)
    hi = min(n, max(cut,max(region))+1+pad)
    a = sorted(region)
    b = [i for i in range(lo,hi) if i not in region]
    a_done, b_done = masks(a), masks(b)
    a_reads, b_reads = used_suffix(a), used_suffix(b)
    prefix = (1<<lo)-1
    initial = (1<<32)-1
    tail = used_suffix(range(hi,n))[0] | sum(1<<v for v in output_set)
    start, stop = (0,0),(len(a),len(b))

    # Enumerate reachable states, then remove states that cannot reach the exit.
    edges = defaultdict(list)
    forward = {start}
    topo = [(i,j) for i in range(len(a)+1) for j in range(len(b)+1)]
    for state in topo:
        if state not in forward:
            continue
        i, j = state
        done = prefix | a_done[i] | b_done[j]
        for idx, chain, target in ((i,a,(i+1,j)),(j,b,(i,j+1))):
            if idx>=len(chain):
                continue
            gate = chain[idx]
            if dependency_bits[gate] & ~done:
                continue
            pos = lo+i+j
            if (gate==q and p<lo and pos>=q) or (gate==p and q>=hi and pos<=p):
                continue
            edges[state].append((target,gate))
            forward.add(target)
    finish = {stop}
    for state in reversed(topo):
        edges[state] = [(t,g) for t,g in edges[state] if t in finish]
        if edges[state]:
            finish.add(state)
    if start not in finish:
        print('case',p,q,cut,a,(lo,hi),len(finish),'INFEASIBLE',0,flush=True)
        return 'INFEASIBLE'
    reachable = {start}
    for state in topo:
        if state in reachable:
            reachable.update(t for t,g in edges[state])
    finish &= reachable

    model = cp_model.CpModel()
    tiers = [[model.new_bool_var(f'v{v}t{t}') for t in range(1,8)] for v in range(nvalues)]
    for v, opts in enumerate(tiers):
        model.add_exactly_one(opts)
        old_tier = ea.addr_cost(control_placement[v])
        # Pin unchanged intervals in the fast probe only.
        if pinned and all(not(lo < t <= hi) for t in (old_birth[v],old_end[v])):
            model.add(opts[old_tier-1] == 1)
        for t, lit in enumerate(opts,1):
            model.add_hint(lit, t==old_tier)
    model.add(sum(t*reads[v]*lit for v,opts in enumerate(tiers)
                  for t,lit in enumerate(opts,1))<=cap)

    arcs = {}
    incoming = defaultdict(list)
    outgoing = defaultdict(list)
    position = defaultdict(list)
    for state in topo:
        if state not in finish:
            continue
        for target, gate in edges[state]:
            lit = model.new_bool_var(f'arc{state}_{gate}')
            arcs[state, target] = gate, lit
            incoming[target].append(lit)
            outgoing[state].append(lit)
            if gate in (p,q):
                position[gate].append((lo+sum(state))*lit)

    def live_at(pos):
        return sum(1<<v for v in range(nvalues) if old_birth[v] <= pos < old_end[v])

    constant = {live_at(x) for x in range(n+1) if x <= lo or x >= hi}
    def state_live(state):
        i,j = state
        done = prefix | a_done[i] | b_done[j]
        return ((done<<32) | initial) & (a_reads[i] | b_reads[j] | tail)

    if frontier:
        by_layer = defaultdict(list)
        by_executed_gate = defaultdict(list)
        for state in finish:
            by_layer[sum(state)].append(state_live(state))
            for target, gate in edges[state]:
                by_executed_gate[gate].append(state_live(target))
        # Every valid path visits one node per layer and runs each gate once.
        for states in (*by_layer.values(), *by_executed_gate.values()):
            constant.add(reduce(and_,states))

    def restrict(live, condition=None):
        values = [v for v in range(nvalues) if live & (1<<v)]
        for tier in range(7):
            capacity = 2*tier+1
            if len(values) > capacity:
                c = model.add(sum(tiers[v][tier] for v in values) <= capacity)
                if condition is not None:
                    c.only_enforce_if(condition)

    maximal = []
    for live in sorted(constant,key=int.bit_count,reverse=True):
        if all(live & ~m for m in maximal):
            maximal.append(live)
            restrict(live)
    for state in topo:
        if state not in finish:
            continue
        if state == start:
            model.add_exactly_one(outgoing[state])
        elif state == stop:
            model.add_exactly_one(incoming[state])
        else:
            visited = model.new_bool_var(f'state{state}')
            model.add(sum(incoming[state]) == visited)
            model.add(sum(outgoing[state]) == visited)
            live = state_live(state)
            if all(live & ~m for m in maximal):
                restrict(live,visited)
    model.add((sum(position[q]) if lo<=q<hi else q) -
              (sum(position[p]) if lo<=p<hi else p) <= q-p-1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 121
    if frontier:
        solver.parameters.linearization_level = 2
    status = solver.solve(model)
    print('case',p,q,cut,a,(lo,hi),len(finish),solver.status_name(status),
          round(solver.wall_time,3),flush=True)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return solver.status_name(status)
    state = start
    weave = []
    while state != stop:
        target, gate = next((t,g) for t,g in edges[state] if solver.value(arcs[state,t][1]))
        weave.append(gate)
        state = target
    order = identity[:lo]+tuple(weave)+identity[hi:]
    score, exact, ir = allocate(order, wide=True, time_limit=20)
    assert exact and ir and score<=cap
    record = dict(row,score=score,exact=exact,order=order,region=a,
                  span=[q-p,order.index(q)-order.index(p)])
    (W/'lattice_best.json').write_text(json.dumps(record))
    (W/'lattice_best.ir').write_text(ir)
    return solver.status_name(status)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seconds',type=float,default=4)
    ap.add_argument('--budget',type=int,default=110)
    ap.add_argument('--pad',type=int,default=3)
    ap.add_argument('--pinned',action='store_true')
    ap.add_argument('--cap',type=int,default=664)
    ap.add_argument('--enlarge',action='store_true')
    ap.add_argument('--frontier',action='store_true')
    args = ap.parse_args()
    end = time.monotonic()+args.budget
    rows = [json.loads(line) for line in (W/'sweep_scores.jsonl').read_text().splitlines()]
    rng = random.Random(121)
    eligible = [(r['score'],rng.random(),r) for r in rows if r['score']<=668]
    eligible.sort()
    stats = Counter()
    seen = set()
    for _, _, row in eligible:
        core = set(row['region'])
        cases = [core]
        if args.enlarge:
            touched = {v for i in core for v in ops[i].srcs} | {ops[i].dest for i in core}
            for i in range(max(0,min(core)-4),min(n,max(core)+5)):
                if i not in core and (ops[i].dest in touched or touched.intersection(ops[i].srcs)):
                    cases.append(core|{i})
        for region in cases:
            if time.monotonic()>=end:
                print('counts',dict(stats),flush=True)
                return
            key = row['partial'], row['cut'], tuple(sorted(region))
            if key in seen or len(region)>6:
                continue
            seen.add(key)
            status = solve(row,region,args.pad,args.seconds,args.cap,args.pinned,args.frontier)
            stats[status] += 1
            if status in ('OPTIMAL','FEASIBLE'):
                print('counts',dict(stats),flush=True)
                return
    print('counts',dict(stats),flush=True)


if __name__=='__main__':
    main()
