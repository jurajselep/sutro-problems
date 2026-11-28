from pathlib import Path
from math import isqrt
from collections import defaultdict
from itertools import combinations
import argparse
import fcntl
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
    suffix = right
    # Extra captures use separate operation slots. The original suffix moves
    # in the SSA numbering only; its physical text stays unchanged.
    live_at_left = {a:v for v,a in enumerate(addresses[:len(initial)+left])}
    extra = [(live_at_left[int(a)],1,None) for a in args.extra.split(',') if a]
    if args.handoff is not None:
        op = args.handoff
        assert left <= op < right and ops[op][0] == 'copy'
        original = len(initial)+op
        if original not in outputs and not any(original in ss for _,ss in ops[right:]):
            raise ValueError('The handoff must preserve a value read after the window')
        extra.append((ops[op][1][0],addresses[original],original))
    handoffs = set()
    for source, address, handoff in extra:
        index = right + len(initial)
        addresses.insert(index, address)
        ops.insert(right, ('copy', (source if handoff is None else handoff,)))
        base_cost.insert(right, 0)
        def shift(v):
            return index if v == handoff else v + (v >= index)
        for i in range(right+1, len(ops)):
            op, ss = ops[i]
            ops[i] = op, tuple(shift(v) for v in ss)
        outputs = [shift(v) for v in outputs]
        if handoff is not None:
            handoffs.add(right)
        right += 1
        n += 1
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
    pos = {
        i:model.new_int_var(0 if i >= suffix else max(0,i-left-args.band),
                            width-1 if i >= suffix else min(width-1,i-left+args.band),
                            f'p{i}')
        for i in range(left,right)
    }
    for edge in args.before:
        a,b = map(int,edge.split(','))
        model.add(pos[a] < pos[b])

    optional = {
        i:model.new_bool_var(f'run{i}') for i in range(left,right)
        if i not in handoffs and (i >= suffix or (args.drop and ops[i][0] == 'copy'
                           and max(users[first+i], default=i) < right))
    }
    slots = [
        model.new_optional_fixed_size_interval_var(p,1,optional[i],f'slot{i}')
        if i in optional else model.new_fixed_size_interval_var(p,1,f'slot{i}')
        for i,p in pos.items()
    ]
    model.add_no_overlap(slots)
    if args.require_omit:
        candidates_to_drop = [b for i,b in optional.items() if i < suffix]
        model.add(sum(candidates_to_drop) < len(candidates_to_drop))
    if args.max_extra is not None:
        model.add(sum(optional[i] for i in range(suffix,right) if i in optional) <= args.max_extra)
    if args.require_extra:
        model.add(sum(optional[i] for i in range(suffix,right) if i in optional) >= 1)
    for i,b in optional.items():
        model.add_hint(b,int(i<suffix))
    for i,p in pos.items():
        if i not in handoffs:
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
    permitted_roots = {roots[live_at_left[int(a)]] for a in args.route_roots.split(',') if a}
    # Decompose each terminal sum into a maximal connected in-window
    # reduction tree. Leaves may be frozen boundary values.
    tree_flags = {}
    tree_charge = set()
    absorbed = set()
    for root in reversed(range(first+left,first+right)):
        if args.no_trees or root in absorbed or ops[root-first][0] != 'add':
            continue
        def flatten(v):
            if (first+left <= v < first+right and ops[v-first][0] == 'add'
                    and (v == root or len(users[v]) == 1)):
                a,b = ops[v-first][1]
                l1,r1 = flatten(a)
                l2,r2 = flatten(b)
                return l1+l2,r1+r2+[v]
            return [v],[]
        leaves, reductions = flatten(root)
        if len(reductions) < 2:
            continue
        absorbed.update(reductions)
        # Recursively select the next unordered pair to reduce. For the
        # balanced tree, only one order for the two independent nodes is
        # needed when the instruction bandwidth is unrestricted.
        def recipes(values, remaining):
            if not remaining:
                yield ()
                return
            out,*later = remaining
            for pair in combinations(values,2):
                todo = [v for v in values if v not in pair]+[out]
                for tail in recipes(todo,later):
                    yield (tuple(sorted(pair)),)+tail
        possibilities = list(recipes(leaves,reductions))
        orig = tuple(tuple(sorted(ops[v-first][1])) for v in reductions)
        flags = [model.new_bool_var(f'tree{root}_{idx}') for idx in range(len(possibilities))]
        model.add_exactly_one(flags)
        for f,recipe in zip(flags,possibilities):
            model.add_hint(f,int(recipe==orig))
        for step,out in enumerate(reductions):
            for j in range(2):
                cases = defaultdict(list)
                for f,recipe in zip(flags,possibilities):
                    cases[recipe[step][j]].append(f)
                tree_flags[out-first,j] = cases
        tree_charge.update(leaves+reductions[:-1])
    unconditional = defaultdict(list)
    conditional = defaultdict(list)
    tree_unconditional = defaultdict(int)
    routes = {}
    for i in range(left,right):
        for j,s in enumerate(ops[i][1]):
            cases = tree_flags.get((i,j))
            if cases is not None:
                alts = list(cases)
                s = sorted(ops[i][1])[j]
            else:
                eligible = candidates[roots[s]] if not permitted_roots or roots[s] in permitted_roots else [s]
                alts = [v for v in eligible if v != first+i
                    and abs(v-s) <= args.route_radius
                    and (v < first+left or v >= first+suffix or v-first-left-args.band < i-left+args.band)]
            if i in handoffs:
                alts = [first+args.handoff]
                s = alts[0]
            if s not in alts:
                alts.append(s)
            if len(alts) == 1 and i not in optional and alts[0]-first not in optional:
                unconditional[s].append(pos[i])
                if cases is not None:
                    tree_unconditional[s] += 1
                continue
            flags = {}
            for v in alts:
                flag = model.new_bool_var(f'r{i}_{j}_{v}')
                flags[v] = flag
                model.add_hint(flag,int(v==s and i<suffix))
                if v-first in optional:
                    model.add_implication(flag,optional[v-first])
                if cases is not None:
                    model.add(flag == sum(cases[v]))
                if v >= first+left:
                    model.add(pos[v-first] < pos[i]).only_enforce_if(flag)
                actual_read = model.new_int_var(0,width-1,f'u{i}_{j}_{v}')
                model.add(actual_read == pos[i]).only_enforce_if(flag)
                model.add(actual_read == 0).only_enforce_if(~flag)
                model.add_hint(actual_read,i-left if v==s and i<suffix else 0)
                conditional[v].append(actual_read)
            if i in optional:
                model.add(sum(flags.values()) == optional[i])
            else:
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
    promotions = []
    value_tier = {}
    for v in starts:
        cost_weight = (len(unconditional[v]) - tree_unconditional[v] + (v in tree_charge)
                       + (args.color_exit and v in outputs))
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
            if v-first < suffix and abs(t-tier(addr)) > args.tier_band:
                continue
            b = model.new_bool_var(f'a{v}_{g}')
            chosen[v,g] = b
            bs.append(b)
            by_tier[t].append(b)
            model.add_hint(b,int(addr in pool and v-first<suffix))
            it = model.new_optional_interval_var(starts[v],sizes[v],ends[v],b,f'i{v}_{g}')
            buckets[g].append(it)
        if v-first in optional:
            model.add(sum(bs) == optional[v-first])
        else:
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
        promotions += [cost_weight * (tier(pool[0])-tier(addresses[v])) * chosen[v,g]
                       for g,pool in enumerate(groups)
                       if (v,g) in chosen and tier(pool[0]) > tier(addresses[v])]
    for arg in args.value_tier:
        op,min_tier,max_tier = map(int,arg.split(','))
        value = first + op
        model.add_linear_constraint(value_tier[value],min_tier,max_tier)
        if op in optional:
            model.add(optional[op] == 1)
    if args.pivot is not None:
        anchor = pos[args.pivot]
        if args.cut_crossings is not None:
            crossing = []
            for i in range(left,suffix):
                if i == args.pivot:
                    continue
                moved = model.new_bool_var(f'crossed_cut{i}')
                crossed = pos[i] > anchor if i < args.pivot else pos[i] < anchor
                stayed = pos[i] < anchor if i < args.pivot else pos[i] > anchor
                model.add(crossed).only_enforce_if(moved)
                guards = [~moved]
                if i in optional:
                    model.add_implication(moved,optional[i])
                    guards.append(optional[i])
                model.add(stayed).only_enforce_if(guards)
                crossing.append(moved)
            model.add(sum(crossing) <= args.cut_crossings)
        occupancy = defaultdict(list)
        for v in starts:
            born = model.new_bool_var(f'born_at_cut{v}')
            needed = model.new_bool_var(f'needed_at_cut{v}')
            model.add(starts[v] < anchor).only_enforce_if(born)
            model.add(starts[v] >= anchor).only_enforce_if(~born)
            model.add(ends[v] >= anchor).only_enforce_if(needed)
            model.add(ends[v] < anchor).only_enforce_if(~needed)
            for g,pool in enumerate(groups):
                t = tier(pool[0])
                if t > 3:
                    continue
                if v in fixed and fixed[v] in pool:
                    flags = [born,needed]
                elif (v,g) in chosen:
                    flags = [born,needed,chosen[v,g]]
                else:
                    continue
                on_cut = model.new_bool_var(f'cut{v}_{g}')
                model.add_bool_and(flags).only_enforce_if(on_cut)
                model.add_bool_or([~b for b in flags]).only_enforce_if(~on_cut)
                occupancy[g].append(on_cut)
                if t == 1 and args.cut_owner == v-first:
                    model.add(on_cut == 1)
        for g, flags in occupancy.items():
            model.add(sum(flags) <= len(groups[g]))
    for pool, intervals in zip(groups,buckets):
        if len(pool) == 1:
            model.add_no_overlap(intervals)
        else:
            model.add_cumulative(intervals,[1]*len(intervals),len(pool))
    for t,intervals in tier_buckets.items():
        model.add_cumulative(intervals,[1]*len(intervals),2*t-1)
    read_costs = {}
    for (i,j), flags in routes.items():
        read_cost = model.new_int_var(0,tier(max_addr),f'cost{i}_{j}')
        if i in optional:
            model.add(read_cost == 0).only_enforce_if(~optional[i])
        else:
            model.add(read_cost >= 1)
        for v,flag in flags.items():
            model.add(read_cost == value_tier[v]).only_enforce_if(flag)
        model.add_hint(read_cost,tier(addresses[ops[i][1][j]]) if i<suffix else 0)
        read_costs[i,j] = read_cost
        if (i,j) not in tree_flags:
            costs.append(read_cost)
            reference = tier(addresses[ops[i][1][j]]) if i < suffix else 0
            if args.promotions is not None:
                higher = model.new_int_var(0,tier(max_addr),f'up{i}_{j}')
                model.add(higher >= read_cost-reference)
                promotions.append(higher)
    if args.promotions is not None:
        model.add(sum(promotions) <= args.promotions)
    instruction_cost = {}
    for i in range(left,right):
        opcode, operands = ops[i]
        if (i,0) in tree_flags:
            operands = tuple(sorted(operands))
        if i in handoffs:
            operands = (first+args.handoff,)
        instruction_cost[i] = sum(read_costs[i,j] if (i,j) in read_costs else value_tier[v]
                                  for j,v in enumerate(operands))
        if opcode in ('mul','add','sub'):
            model.add(instruction_cost[i] >= 3)
    if args.phase_savings:
        side,split = args.phase_savings.split(',')
        split = int(split)
        indexes = range(left,split) if side == 'early' else range(split,right)
        model.add(sum(instruction_cost[i] for i in indexes)
                  <= sum(base_cost[i] for i in indexes)-1)
        model.add(sum(instruction_cost.values()) == sum(costs))
    outside = base_score-sum(base_cost[left:right])
    if args.color_exit:
        outside -= sum(tier(addresses[v]) for v in outputs)
    objective = sum(costs)+outside
    model.add(objective <= base_score+args.delta)
    if args.diversify:
        changes = []
        for i,p in pos.items():
            moved = model.new_bool_var(f'moved{i}')
            model.add(p != i-left).only_enforce_if(moved)
            model.add(p == i-left).only_enforce_if(~moved)
            changes.append(moved)
        changed_tiers = [b for (v,g),b in chosen.items()
                         if tier(groups[g][0]) != tier(addresses[v])]
        model.maximize(sum(changes)+3*sum(changed_tiers))
    elif not args.feasibility:
        model.minimize(objective)
    print(f'window [{left},{suffix}) with {right-suffix} extra slots, cost={base_score-outside} base={base_score} '
          f'tree_reads={len(tree_flags)} routed_reads={len(routes)} fixed={len(fixed)} free={len(internal)} cap={base_score+args.delta}',flush=True)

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
                if i in optional and not self.value(optional[i]):
                    continue
                opcode, sources = ops[i]
                selected = [next(v for v,b in routes[i,j].items() if self.value(b))
                            if (i,j) in routes else sorted(sources)[j] if (i,j) in tree_flags
                            else s for j,s in enumerate(sources)]
                operands = [result[first+i], *(result[s] for s in selected)]
                ir.append(opcode+' '+','.join(map(str,operands)))
            ir += ([','.join(str(result[v]) for v in outputs)] if args.color_exit else lines[suffix+1:])
            text = '\n'.join(ir)+'\n'
            score = matmul.score_4x4(text)
            assert score == self.value(objective), (score,self.value(objective))
            Path(args.output).write_text(text)
            print(f'canonical score {score} at {self.wall_time:.3f}s',flush=True)
            incumbent = Path('candidate/best_4x4.ir')
            if score < base_score:
                with Path('work/proposal.lock').open('w') as lock:
                    fcntl.flock(lock, fcntl.LOCK_EX)
                    if score < matmul.score_4x4(incumbent.read_text()):
                        temporary = Path('work/pending-candidate.ir')
                        temporary.write_text(text)
                        temporary.replace(incumbent)
                self.stop_search()

    solver = cp_model.CpSolver()
    solver.parameters.random_seed = 210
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
    p.add_argument('--promotions',type=int)
    p.add_argument('--pivot',type=int)
    p.add_argument('--phase-savings')
    p.add_argument('--cut-owner',type=int)
    p.add_argument('--cut-crossings',type=int)
    p.add_argument('--value-tier',action='append',default=[])
    p.add_argument('--before',action='append',default=[])
    p.add_argument('--extra',default='')
    p.add_argument('--drop',action='store_true')
    p.add_argument('--require-omit',action='store_true')
    p.add_argument('--feasibility',action='store_true')
    p.add_argument('--diversify',action='store_true')
    p.add_argument('--require-extra',action='store_true')
    p.add_argument('--max-extra',type=int)
    p.add_argument('--handoff',type=int)
    p.add_argument('--route-roots',default='')
    p.add_argument('--no-trees',action='store_true')
    p.add_argument('--color-exit',action='store_true')
    p.add_argument('--route-radius',type=int,default=200)
    p.add_argument('--seconds',type=float,default=5)
    p.add_argument('--threads',type=int,default=2)
    p.add_argument('--delta',type=int,default=-1)
    search(p.parse_args())
