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
    # An input and its copies have the same semantic value. At the left cut
    # only the latest version of each physical address is available.
    roots = list(range(first))
    for i, (op, sources) in enumerate(ops):
        roots.append(roots[sources[0]] if op == 'copy' else first+i)
    memory = {addr:v for v,addr in enumerate(addresses[:first+left])}
    candidates = defaultdict(list)
    for v in sorted(set(memory.values()) | set(range(first+left,first+right))):
        candidates[roots[v]].append(v)
    unconditional = defaultdict(list)
    conditional = defaultdict(list)
    routes = {}
    for i in range(left,right):
        for j,s in enumerate(ops[i][1]):
            alts = [v for v in candidates[roots[s]] if v != first+i
                    and abs(v-s) <= args.route_radius
                    and (v < first+left or v-first-left-args.band < i-left+args.band)]
            if s not in alts:
                alts.append(s)
            if len(alts) == 1:
                unconditional[s].append(pos[i])
                continue
            flags = {}
            for v in alts:
                flag = model.new_bool_var(f'r{i}_{j}_{v}')
                flags[v] = flag
                model.add_hint(flag,int(v==s))
                if v >= first+left:
                    model.add(pos[v-first] < pos[i]).only_enforce_if(flag)
                actual_read = model.new_int_var(0,width-1,f'u{i}_{j}_{v}')
                model.add(actual_read == pos[i]).only_enforce_if(flag)
                model.add(actual_read == 0).only_enforce_if(~flag)
                model.add_hint(actual_read,i-left if v==s else 0)
                conditional[v].append(actual_read)
            model.add_exactly_one(flags.values())
            routes[i,j] = flags

    starts, ends, sizes = {}, {}, {}
    fixed = {}
    internal = []
    for v, adr in enumerate(addresses):
        i = v-first
        reads = users[v]
        last = max(reads, default=i)
        if i >= right or (i < left and last < left and v not in conditional):
            continue
        start = pos.get(i,0)
        reads_inside = unconditional[v]
        if i >= left:
            for p in reads_inside:
                model.add(start < p)
        if last >= right:
            end = width
        else:
            # A routed-away copy still performs its write and occupies the
            # destination for that instruction.
            write_end = [start+1] if i >= left else [0]
            end = model.new_int_var(0,width,f'e{v}')
            model.add_max_equality(end, reads_inside + conditional[v] + write_end)
            model.add_hint(end,max(0,last-left, i-left+1 if i>=left else 0))
        starts[v], ends[v] = start,end
        duration = model.new_int_var(0,width,f'd{v}')
        model.add(duration == end-start)
        baseline_end = width if last >= right else max(0,last-left,i-left+1 if i>=left else 0)
        model.add_hint(duration, baseline_end - max(0,i-left))
        sizes[v] = duration
        if i < left or last >= right:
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
    value_tier = {}
    for v in starts:
        cost_weight = len(unconditional[v])
        if v in fixed:
            g = groups.index([fixed[v]])
            interval = model.new_interval_var(starts[v],sizes[v],ends[v],f'i{v}')
            buckets[g].append(interval)
            t = tier(fixed[v])
            tier_buckets[t].append(interval)
            costs.append(t*cost_weight)
            value_tier[v] = t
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
        tier_terms = []
        for t, indicators in by_tier.items():
            presence = model.new_bool_var(f't{v}_{t}')
            model.add(presence == sum(indicators))
            tier_buckets[t].append(model.new_optional_interval_var(
                starts[v],sizes[v],ends[v],presence,f'ti{v}_{t}'))
            tier_terms.append(t*presence)
            costs.append(t*cost_weight*presence)
        value_tier[v] = sum(tier_terms)
    for pool, intervals in zip(groups,buckets):
        if len(pool) == 1:
            model.add_no_overlap(intervals)
        else:
            model.add_cumulative(intervals,[1]*len(intervals),len(pool))
    for t,intervals in tier_buckets.items():
        model.add_cumulative(intervals,[1]*len(intervals),2*t-1)
    for (i,j), flags in routes.items():
        read_cost = model.new_int_var(1,tier(max_addr),f'cost{i}_{j}')
        for v,flag in flags.items():
            model.add(read_cost == value_tier[v]).only_enforce_if(flag)
        model.add_hint(read_cost,tier(addresses[ops[i][1][j]]))
        costs.append(read_cost)
    outside = base_score-sum(base_cost[left:right])
    objective = sum(costs)+outside
    model.add(objective <= base_score+args.delta)
    model.minimize(objective)
    print(f'window [{left},{right}) cost={base_score-outside} base={base_score} '
          f'fixed={len(fixed)} free={len(internal)} cap={base_score+args.delta}',flush=True)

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
                selected = [next(v for v,b in routes[i,j].items() if self.value(b))
                            if (i,j) in routes else s for j,s in enumerate(sources)]
                operands = [result[first+i], *(result[s] for s in selected)]
                ir.append(opcode+' '+','.join(map(str,operands)))
            ir += lines[right+1:]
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
    p.add_argument('--output',default='work/window.ir')
    p.add_argument('--left',type=int)
    p.add_argument('--width',type=int,default=22)
    p.add_argument('--band',type=int,default=200)
    p.add_argument('--tier-band',type=int,default=7)
    p.add_argument('--route-radius',type=int,default=200)
    p.add_argument('--seconds',type=float,default=5)
    p.add_argument('--threads',type=int,default=2)
    p.add_argument('--delta',type=int,default=-1)
    search(p.parse_args())
