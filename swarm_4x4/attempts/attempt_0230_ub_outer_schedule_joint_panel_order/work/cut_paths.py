"""Jointly pick a path through paired-branch states and assign per-tier addresses."""
import argparse
from collections import defaultdict, Counter
from itertools import chain
import json
from pathlib import Path
import random

from ortools.sat.python import cp_model
from pairs import W, ops, deps, base, users, producer, sem, ea, identity, packets, allocate

output = set(base.outputs)
value_ids = range(32+len(ops))
reads = [len(users[v]) + (v in output) for v in value_ids]
dependencies = [sum(1<<d for d in ds) for ds in deps]
read_masks = [sum(1<<v for v in set(op.srcs)) for op in ops]
initial = (1<<32)-1
full_output = sum(1<<v for v in output)

def masks(gates):
    complete = [0]
    for g in gates:
        complete.append(complete[-1] | (1<<g))
    future = [0]
    for g in reversed(gates):
        future.append(future[-1] | read_masks[g])
    return complete, future[::-1]

def vertices(region, background, prefix, tail):
    """Enumerate reachable (done branch mask, done background prefix) states."""
    region = tuple(sorted(region))
    all_done = (1<<len(region))-1
    bg_done,bg_future = masks(background)
    region_masks = [0] * (all_done+1)
    region_live_reads = [0] * (all_done+1)
    for mask in range(all_done+1):
        for k,g in enumerate(region):
            if mask>>k & 1:
                region_masks[mask] |= 1<<g
            else:
                region_live_reads[mask] |= read_masks[g]
    edges, clique = {},{}
    reachable = {(0,0)}
    end = (all_done,len(background))
    for b in range(len(background)+1):
        for m in range(all_done+1):
            state = (m,b)
            if state not in reachable:
                continue
            done = prefix | bg_done[b] | region_masks[m]
            clique[state] = (initial | (done<<32)) & (tail | bg_future[b] | region_live_reads[m])
            options = [(g,(m|1<<k,b)) for k,g in enumerate(region) if not m>>k&1]
            if b < len(background):
                options.append((background[b],(m,b+1)))
            edges[state] = [(g,nxt) for g,nxt in options if dependencies[g]&~done == 0]
            reachable.update(nxt for _,nxt in edges[state])
    good = {end}
    for state in reversed(edges):
        edges[state] = [(g,nxt) for g,nxt in edges[state] if nxt in good]
        if edges[state]:
            good.add(state)
    return {s:e for s,e in edges.items() if s in good},clique,end

def solve(order, placement, region, targets, lo, hi, cutoff, seconds, tiers):
    pos = {g:i for i,g in enumerate(order)}
    left,right = order[:lo],order[hi:]
    bg = [g for g in order[lo:hi] if g not in region]
    prefix = masks(left)[0][-1]
    tail = masks(right)[1][0] | full_output
    edges, clique, end = vertices(region,bg,prefix,tail)
    model = cp_model.CpModel()
    x = [[model.new_bool_var(f'v{v}t{t}') for t in range(1,tiers+1)] for v in value_ids]
    terms = []
    for v, layer in enumerate(x):
        model.add_exactly_one(layer)
        for t,indicator in enumerate(layer,1):
            terms.append(reads[v]*t*indicator)
            model.add_hint(indicator,t==ea.addr_cost(placement[v]))
    model.add(sum(terms)<=cutoff)
    selected = {s:model.new_bool_var(f's{s}') for s in edges}
    incoming,outgoing = defaultdict(list),defaultdict(list)
    arcs = {}
    positions = defaultdict(list)
    for s,options in edges.items():
        depth = s[0].bit_count()+s[1]
        for g,nxt in options:
            a = model.new_bool_var(f'a{s}_{g}')
            outgoing[s].append(a)
            incoming[nxt].append(a)
            arcs[s,g,nxt]=a
            positions[g].append((lo+depth)*a)
    for s, chosen in selected.items():
        if s != end:
            model.add(sum(outgoing[s])==chosen)
        if s != (0,0):
            model.add(sum(incoming[s])==chosen)
    model.add(selected[0,0]==1)
    model.add(selected[end]==1)
    def at(g):
        return sum(positions[g]) if g in positions else pos[g]
    model.add(sum(at(q)-at(p) for p,q in targets)
              <= sum(pos[q]-pos[p] for p,q in targets)-1)
    # The fixed prefix and suffix have mandatory live sets. Intersect all
    # reachable states at each inside depth to add further mandatory sets.
    fixed = set()
    for outside in (left,right):
        complete,future = masks(outside)
        is_left = outside is left
        prior = 0 if is_left else masks(order[:hi])[0][-1]
        latter = masks(order[lo:])[1][0] | full_output if is_left else full_output
        fixed.update((initial|((prior|done)<<32)) & (latter|need)
                     for done,need in zip(complete,future))
    by_depth = defaultdict(list)
    for s in edges:
        by_depth[s[0].bit_count()+s[1]].append(s)
    for states in by_depth.values():
        common = clique[states[0]]
        for s in states[1:]:
            common &= clique[s]
        fixed.add(common)
    maximal=[]
    for mask in sorted(fixed,key=int.bit_count,reverse=True):
        if not any(mask&sup==mask for sup in maximal):
            maximal.append(mask)
    def capacities(mask, guards=()):
        live = [v for v in value_ids if mask>>v&1]
        for t in range(tiers):
            if len(live)>2*t+1:
                model.add(sum(x[v][t] for v in live)<=2*t+1).only_enforce_if(guards)
    for mask in maximal:
        capacities(mask)
    grouped = defaultdict(list)
    for s in edges:
        grouped[clique[s]].append(s)
    for mask, states in grouped.items():
        if not any(mask&sup==mask for sup in maximal):
            for s in states:
                capacities(mask,selected[s])
    solver=cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=seconds
    solver.parameters.num_workers=1
    status = solver.solve(model)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return solver.status_name(status),len(edges),None
    state=(0,0)
    body=[]
    while state!=end:
        g,nxt=next((g,nxt) for g,nxt in edges[state] if solver.value(arcs[state,g,nxt]))
        body.append(g)
        state=nxt
    return solver.status_name(status),len(edges),left+tuple(body)+right

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--direction',choices=['advance','delay'],default='advance')
    ap.add_argument('--seconds',type=float,default=2)
    ap.add_argument('--cap',type=int,default=664)
    ap.add_argument('--count',type=int,default=15)
    ap.add_argument('--pad',type=int,default=4)
    ap.add_argument('--tiers',type=int,default=7)
    ap.add_argument('--include-stage',action='store_true')
    ap.add_argument('--name',default='paths')
    args=ap.parse_args()
    _, placement = ea.parse_ir_to_ssa((W/'control.ir').read_text())
    rng=random.Random(230)
    items=sorted(packets(identity,args.direction),
                 key=lambda r:(len(r[2])!=2, -sum(q-p for p,q in r[2]), rng.random()))
    counts=Counter()
    for s,region,target,boundary,first,last in items[:args.count]:
        if args.include_stage:
            region=region|{s}
            first=min(first,s)
        lo=max(0,first-args.pad)
        hi=min(len(ops),last+1+args.pad)
        status,nstates,witness=solve(identity,placement,region,target,lo,hi,
                                     args.cap,args.seconds,args.tiers)
        counts[status]+=1
        print(status,nstates,(lo,hi),s,sorted(region),target,flush=True)
        if witness:
            score,ir=allocate(witness,wide=True)
            assert ir and score<=args.cap
            (W/f'{args.name}.ir').write_text(ir)
            (W/f'{args.name}.json').write_text(json.dumps(dict(order=witness,
                score=score,shared=s,region=sorted(region),target=target,window=(lo,hi))))
            break
    print(dict(counts),flush=True)

if __name__=='__main__':
    main()
