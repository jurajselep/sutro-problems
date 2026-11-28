from pathlib import Path
from math import isqrt
from collections import defaultdict
import argparse
import json
from ortools.sat.python import cp_model
import matmul

def tier(addr):
    return isqrt(addr - 1) + 1

def parse(path):
    lines = Path(path).read_text().splitlines()
    initial = list(map(int, lines[0].split(',')))
    current = {address: i for i, address in enumerate(initial)}
    addresses = initial[:]
    ops = []
    for line in lines[1:-1]:
        opcode, args = line.split()
        addr, *sources = map(int, args.split(','))
        ops.append((opcode, tuple(current[s] for s in sources)))
        current[addr] = len(addresses)
        addresses.append(addr)
    outputs = [current[int(x)] for x in lines[-1].split(',')]
    return lines, initial, addresses, ops, outputs

def search(args):
    lines, initial, addresses, ops, outputs = parse(args.input)
    base_score = matmul.score_4x4('\n'.join(lines))
    base_cost = [sum(tier(addresses[s]) for s in sources) for _,sources in ops]
    n = len(ops)
    left = args.left if args.left is not None else max(range(n-args.width+1),
                        key=lambda l:sum(base_cost[l:l+args.width]))
    right = left+args.width
    width = right-left
    if args.color_exit and right != n:
        raise ValueError("Exit coloring requires a window ending at the final instruction")
    first = len(initial)
    users = defaultdict(list)
    for i, (_, sources) in enumerate(ops):
        for s in sources:
            users[s].append(i)
    for s in outputs:
        users[s].append(n)
    model = cp_model.CpModel()
    pos = {i:model.new_int_var(max(0, i-left-args.band), min(width-1, i-left+args.band),
                              f'p{i}') for i in range(left, right)}
    model.add_all_different(pos.values())
    for i,p in pos.items():
        model.add_hint(p,i-left)
    starts, ends, sizes = {}, {}, {}
    fixed = {}
    internal = []
    by_value_tier = {}
    for v, adr in enumerate(addresses):
        i = v-first
        reads = users[v]
        last = max(reads, default=i)
        if i >= right or (i < left and last < left):
            continue
        start = pos.get(i,0)
        reads_inside = [pos[k] for k in reads if left <= k < right]
        if i >= left:
            for p in reads_inside:
                model.add(start < p)
        if last >= right:
            end = width
        elif reads_inside:
            end = model.new_int_var(0,width-1,f'e{v}')
            model.add_max_equality(end, reads_inside)
            model.add_hint(end,last-left)
        else:
            raise ValueError('unexpected dead write')
        starts[v], ends[v] = start,end
        duration = model.new_int_var(0,width,f'd{v}')
        model.add(duration == end-start)
        model.add_hint(duration, (width if last >= right else last-left) - max(0,i-left))
        sizes[v] = duration
        if i < left or (last >= right and not args.color_exit):
            fixed[v] = adr
        else:
            internal.append(v)

    # Symmetric addresses without pinned lifetimes share an exact-capacity pool.
    # Every address with a pinned lifetime gets its own resource.
    max_addr = max(addresses)
    pinned = set(fixed.values())
    groups = [[addr] for addr in sorted(pinned)]
    for t in range(1,tier(max_addr)+1):
        pool = [a for a in range((t-1)**2+1,t*t+1) if a not in pinned]
        if pool:
            groups.append(pool)
    buckets = [[] for _ in groups]
    tier_buckets = defaultdict(list)
    chosen = {}
    costs = []
    for v in starts:
        cost_weight = sum(left <= k < right for k in users[v]) + (args.color_exit and v in outputs)
        if v in fixed:
            g = groups.index([fixed[v]])
            interval = model.new_interval_var(starts[v],sizes[v],ends[v],f'i{v}')
            buckets[g].append(interval)
            t = tier(fixed[v])
            tier_buckets[t].append(interval)
            costs.append(t*cost_weight)
            by_value_tier[v,t] = 1
            continue
        bs = []
        by_tier = defaultdict(list)
        for g, pool in enumerate(groups):
            t = tier(pool[0])
            addr = addresses[v]
            if abs(t-tier(addr)) > args.tier_band:
                continue
            b = model.new_bool_var(f'a{v}_{g}')
            chosen[v,g] = b
            bs.append(b)
            by_tier[t].append(b)
            model.add_hint(b,int(addr in pool))
            it = model.new_optional_interval_var(starts[v],sizes[v],ends[v],b,f'i{v}_{g}')
            buckets[g].append(it)
        model.add_exactly_one(bs)
        for t, indicators in by_tier.items():
            presence = model.new_bool_var(f't{v}_{t}')
            model.add(presence == sum(indicators))
            by_value_tier[v,t] = presence
            tier_buckets[t].append(model.new_optional_interval_var(
                starts[v],sizes[v],ends[v],presence,f'ti{v}_{t}'))
            costs.append(t*cost_weight*presence)
    for pool, intervals in zip(groups,buckets):
        if len(pool) == 1:
            model.add_no_overlap(intervals)
        else:
            model.add_cumulative(intervals,[1]*len(intervals),len(pool))
    for t,intervals in tier_buckets.items():
        model.add_cumulative(intervals,[1]*len(intervals),2*t-1)
    # For each event, transitive dependencies give order-independent
    # resident sets just before and just after that event.
    ancestors = {}
    for i in range(left,right):
        direct = {v-first for v in ops[i][1] if v >= first+left}
        ancestors[i] = direct | set().union(*(ancestors[p] for p in direct))
    groups_of_live = set()
    for i in range(left,right):
        after = {j for j in range(i+1,right) if i in ancestors[j]}
        before = ancestors[i]
        for includes_event in (False, True):
            defs = before|{i} if includes_event else before
            uses = after if includes_event else after|{i}
            live = frozenset(v for v in starts if (v-first<left or v-first in defs)
                             and any(k>=right or k in uses for k in users[v]))
            groups_of_live.add(live)
    cliques = [vs for vs in groups_of_live if not any(vs < ws for ws in groups_of_live)]
    for vs in sorted(cliques,key=lambda vs:tuple(sorted(vs))):
        for t in tier_buckets:
            terms = [by_value_tier[v,t] for v in sorted(vs) if (v,t) in by_value_tier]
            if len(terms) > 2*t-1:
                model.add(sum(terms)<=2*t-1)
        for g,pool in enumerate(groups):
            terms = [1 if v in fixed else chosen[v,g] for v in sorted(vs)
                     if (v in fixed and fixed[v] in pool) or (v,g) in chosen]
            if len(terms) > len(pool):
                model.add(sum(terms)<=len(pool))
    # Prefix comparisons are shared across births and reads. Add an exact
    # time-indexed encoding for the cheapest address tiers.
    comparisons = {}
    def completed(i,k):
        if i < left or i-left+args.band <= k:
            return True
        if i >= right or i-left-args.band > k:
            return False
        key = i,k
        if key not in comparisons:
            b = model.new_bool_var(f'completed{i}_{k}')
            model.add(pos[i] <= k).only_enforce_if(b)
            model.add(pos[i] > k).only_enforce_if(~b)
            comparisons[key] = b
        return comparisons[key]

    for k in range(0,width,args.grid_step):
        for t in range(1,args.grid_tiers+1):
            residents = []
            for v in sorted(starts):
                assigned = by_value_tier.get((v,t))
                if assigned is None:
                    continue
                born = completed(v-first,k)
                if born is False:
                    continue
                done = [completed(i,k) for i in users[v]]
                done = [b for b in done if b is not True]
                if not done:
                    continue
                if any(b is False for b in done):
                    still = True
                elif len(done) == 1:
                    still = ~done[0]
                else:
                    still = model.new_bool_var(f'still{v}_{t}_{k}')
                    model.add_max_equality(still,[~b for b in done])
                factors = [x for x in (born,still,assigned) if not isinstance(x,int)]
                if not factors:
                    resident = 1
                elif len(factors) == 1:
                    resident = factors[0]
                else:
                    resident = model.new_bool_var(f'live{v}_{t}_{k}')
                    model.add_min_equality(resident,factors)
                residents.append(resident)
            if len(residents) > 2*t-1:
                model.add(sum(residents) <= 2*t-1)
    upgrades = []
    downgrades = []
    for v in internal:
        original = tier(addresses[v])
        coefficient = sum(left <= k < right for k in users[v]) + (args.color_exit and v in outputs)
        for t in tier_buckets:
            picked = by_value_tier.get((v,t))
            if picked is None:
                continue
            if t < original:
                upgrades.append((original-t)*coefficient*picked)
            elif t > original:
                downgrades.append((t-original)*coefficient*picked)
    model.add(sum(upgrades) <= args.upgrade_budget)
    model.add(sum(downgrades) <= args.upgrade_budget-1)
    outside = base_score-sum(base_cost[left:right])
    if args.color_exit:
        outside -= sum(tier(addresses[v]) for v in outputs)
    objective = sum(costs)+outside
    model.add(objective <= base_score+args.delta)
    model.minimize(objective)
    print(f'window [{left},{right}) cost={base_score-outside} base={base_score} '
          f'cliques={len(cliques)} fixed={len(fixed)} free={len(internal)} cap={base_score+args.delta}',flush=True)

    class Emit(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self):
            result = fixed.copy()
            for g,pool in enumerate(groups):
                active = [v for v in internal if (v,g) in chosen and self.value(chosen[v,g])]
                available = dict.fromkeys(pool,0)
                for v in sorted(active,key=lambda v:self.value(starts[v])):
                    a = next(a for a,e in available.items() if e <= self.value(starts[v]))
                    available[a] = self.value(ends[v])
                    result[v] = a
            result = {**dict(enumerate(addresses)), **result}
            order = sorted(pos,key=lambda i:self.value(pos[i]))
            ir = lines[:left+1]
            for i in order:
                opcode, sources = ops[i]
                operands = [result[first+i], *(result[s] for s in sources)]
                ir.append(opcode+' '+','.join(map(str,operands)))
            ir += ([','.join(str(result[v]) for v in outputs)] if args.color_exit else lines[right+1:])
            text = '\n'.join(ir)+'\n'
            score = matmul.score_4x4(text)
            assert score == self.objective_value, (score,self.objective_value)
            Path(args.output).write_text(text)
            print(f'canonical score {score} at {self.wall_time:.3f}s',flush=True)
            if score < 665:
                Path('candidate/best_4x4.ir').write_text(text)
                self.stop_search()

    solver = cp_model.CpSolver()
    solver.parameters.random_seed = 105
    solver.parameters.num_search_workers = args.threads
    solver.parameters.max_time_in_seconds = args.seconds
    status = solver.solve(model, Emit())
    print(solver.response_stats(),flush=True)

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--input',default='work/control.ir')
    p.add_argument('--upgrade-budget',type=int,required=True)
    p.add_argument('--grid-tiers',type=int,default=3)
    p.add_argument('--grid-step',type=int,default=1)
    p.add_argument('--color-exit',action='store_true')
    p.add_argument('--output',default='work/window.ir')
    p.add_argument('--left',type=int)
    p.add_argument('--width',type=int,default=22)
    p.add_argument('--band',type=int,default=200)
    p.add_argument('--tier-band',type=int,default=7)
    p.add_argument('--seconds',type=float,default=5)
    p.add_argument('--threads',type=int,default=2)
    p.add_argument('--delta',type=int,default=-1)
    search(p.parse_args())
