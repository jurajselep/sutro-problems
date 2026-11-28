"""Time-indexed frozen-boundary scheduling with replica routing."""
import argparse
from collections import defaultdict
from itertools import combinations
from math import isqrt
from pathlib import Path

import matmul
from ortools.sat.python import cp_model

p = argparse.ArgumentParser()
p.add_argument('--input', default='candidate/best_4x4.ir')
p.add_argument('--output', default='work/witness.ir')
p.add_argument('--left', type=int, default=80)
p.add_argument('--right', type=int, default=137)
p.add_argument('--active', type=int, default=80)
p.add_argument('--band', type=int, default=7)
p.add_argument('--seconds', type=float, default=20)
p.add_argument('--cap', type=int, default=664)
p.add_argument('--workers', type=int, default=2)
p.add_argument('--route', action='store_true')
p.add_argument('--tree', action='store_true')
p.add_argument('--tree-roots', type=int, nargs='+')
p.add_argument('--route-roots', type=int, nargs='+')
p.add_argument('--drop', type=int, default=0, help='Require this many omitted copies')
p.add_argument('--recolor-exit', action='store_true')
p.add_argument('--compress-exit', action='store_true')
p.add_argument('--preserve-exit-tier', action='store_true')
p.add_argument('--relay', type=int, nargs=2, metavar=('ADDRESS', 'ANCHOR'))
p.add_argument('--relay-users', type=int, nargs='+', default=[])
p.add_argument('--before', type=int, nargs=2, action='append', default=[])
p.add_argument('--precede', type=int, nargs='+')
p.add_argument('--cut', type=int)
p.add_argument('--cut-address', type=int, default=1)
p.add_argument('--cut-owner', type=int)
p.add_argument('--list-cut', action='store_true')
p.add_argument('--interval', action='store_true')
p.add_argument('--tier-band', type=int, default=7)
p.add_argument('--order', choices=['mul', 'copy'])
p.add_argument('--moves', type=int, nargs='+')
p.add_argument('--direct-live', action='store_true')
p.add_argument('--fixed-home', type=int, nargs='+', default=[])
p.add_argument('--no-exit-spill', action='store_true')
p.add_argument('--linear', type=int, default=1)
p.add_argument('--complete-hint', action='store_true')
p.add_argument('--lns', action='store_true')
p.add_argument('--remove', type=int, nargs='+', default=[])
p.add_argument('--swapped', type=int, nargs=2)
p.add_argument('--stage-order', type=int, nargs='+')
p.add_argument('--stage-complete', action='store_true')
p.add_argument('--reduction-packets', type=int)
p.add_argument('--packet-slack', type=int, default=0)
p.add_argument('--route-mutable', action='store_true')
p.add_argument('--positions', type=Path)
p.add_argument('--exit-savings-only', action='store_true')
p.add_argument('--promotions', type=int)
p.add_argument('--changed', type=int)
p.add_argument('--retier', type=int, nargs=3, action='append', default=[])
args = p.parse_args()
lines = Path(args.input).read_text().splitlines()
addrs = list(map(int, lines[0].split(',')))
roots = list(range(32))
resident = dict(zip(addrs, roots))
code = {}
for i, line in enumerate(lines[1:-1], 32):
    name, nums = line.split()
    dest, *src = map(int, nums.split(','))
    sources = tuple(resident[a] for a in src)
    code[i] = name, sources
    addrs.append(dest)
    roots.append(roots[sources[0]] if name == 'copy' else i)
    resident[dest] = i
output = [resident[int(a)] for a in lines[-1].split(',')]
left, right = args.left + 32, args.right + 32
inside = list(range(left, right))
relay = None
incoming = set(dict(zip(addrs[:left], range(left))).values())
outgoing = set(output)
outgoing.update(s for i in code if i >= right for s in code[i][1])
outgoing = {v for v in outgoing if v < right}
assert outgoing <= (incoming | set(inside))
tier = lambda a: isqrt(a-1)+1
score0 = matmul.score_4x4('\n'.join(lines)+'\n')
outside_cost = score0-sum(tier(addrs[s]) for i in inside for s in code[i][1])
if args.recolor_exit:
    assert args.right == len(code)
    physical_out = set()
    outside_cost -= sum(tier(addrs[v]) for v in output)
else:
    physical_out = outgoing
if args.relay:
    addr, anchor = args.relay
    v = next(v for v in incoming if addrs[v] == addr)
    relay = 32+len(code)
    code[relay] = 'copy', (v,)
    roots.append(roots[v])
    addrs.append(addr)
    inside.append(relay)
H = len(inside)
m = cp_model.CpModel()
keep = {v:m.new_bool_var(f'keep{v}') for v in inside
        if (args.drop or v-32 in args.remove) and code[v][0] == 'copy' and v not in outgoing and v != relay}
for v in args.remove:
    m.add(keep[v+32] == 0)
if args.drop:
    m.add(sum(keep.values()) <= len(keep)-args.drop)
for k in keep.values():
    m.add_hint(k,1)
pos, bounds = {}, {}
for i in inside:
    anchor = args.relay[1]-args.left if i == relay else i-left
    lo = max(0, anchor-args.band)
    hi = min(H-1, anchor+args.band+(relay is not None))
    if (i < args.active+32 or (args.moves and i-32 not in args.moves)) and i != relay:
        lo = hi = i-left
    bounds[i] = lo, hi
    pos[i] = m.new_int_var(lo, hi, f'p{i}')
    m.add_hint(pos[i], anchor)
m.add_all_different(list(pos.values()))
if args.reduction_packets is not None:
    for o in output:
        if o-32 < args.reduction_packets:
            continue
        chain = []
        stack = [o]
        while stack:
            v = stack.pop()
            if v in pos:
                chain.append(v)
                if code[v][0] == 'add':
                    stack.extend(s for s in code[v][1] if s in pos)
        chain = list(dict.fromkeys(chain))
        if len(chain) < 2:
            continue
        head = m.new_int_var(0,H-1,'')
        tail = m.new_int_var(0,H-1,'')
        m.add_min_equality(head,[pos[v] for v in chain])
        m.add_max_equality(tail,[pos[v] for v in chain])
        m.add(tail-head <= len(chain)-1+args.packet_slack)
if args.positions:
    for position, old_slot in enumerate(map(int,args.positions.read_text().split()), args.left):
        m.add(pos[old_slot+32] == position-args.left)
if args.stage_order:
    stage = {}
    for i in range(4):
        k = 28+i
        stage[i] = [v for v in inside if
                    (code[v][0] == 'copy' and roots[v] == k)
                    or (code[v][0] == 'mul' and k in [roots[s] for s in code[v][1]])]
    if args.stage_complete:
        for v in output:
            source_ops = [v]
            pending = [v]
            while pending:
                u = pending.pop()
                for s in code[u][1]:
                    if s in pos and code[s][0] != 'copy':
                        source_ops.append(s)
                        pending.append(s)
            for group in stage.values():
                if set(group) & set(source_ops):
                    group.extend(s for s in source_ops if s not in group)
                    break
    for a,b in zip(args.stage_order,args.stage_order[1:]):
        assert stage[a] and stage[b]
        for u in stage[a]:
            for v in stage[b]:
                m.add(pos[u] < pos[v])
if args.order:
    ordered = [i for i in inside if code[i][0] == args.order and i != relay]
    for a,b in zip(ordered, ordered[1:]):
        m.add(pos[a] < pos[b])
for a,b in args.before:
    m.add(pos[a+32] < pos[b+32])
if args.precede:
    a,*tail = args.precede
    for b in tail:
        m.add(pos[a+32] < pos[b+32])
if args.swapped:
    a,b = (i+32 for i in args.swapped)
    m.add(pos[a] > pos[b])
users = defaultdict(list)
for i, (_, src) in code.items():
    for s in src:
        users[s].append(i)
patterns = {}
static_tree = defaultdict(int)
if args.tree:
    covered = set()
    def collect(v, root):
        if v not in pos or code[v][0] != 'add' or (v != root and (v in outgoing or len(users[v]) != 1)):
            return [v], []
        a,b = code[v][1]
        u, un = collect(a, root)
        w, wn = collect(b, root)
        return u+w, un+wn+[v]
    def recipes(leaves, nodes):
        if not nodes:
            yield []
            return
        for a,b in combinations(leaves, 2):
            tail = [s for s in leaves if s not in (a,b)] + nodes[:1]
            for suffix in recipes(tail, nodes[1:]):
                yield [tuple(sorted((a,b)))]+suffix
    for i in reversed(inside):
        if i in covered or code[i][0] != 'add':
            continue
        leaves, nodes = collect(i,i)
        if len(nodes) <= 1 or (args.tree_roots and i-32 not in args.tree_roots):
            continue
        covered.update(nodes)
        for source in leaves + nodes[:-1]:
            static_tree[source] += 1
        flags = []
        for k, recipe in enumerate(recipes(leaves,nodes)):
            flag = m.new_bool_var(f'tree{i}_{k}')
            flags.append(flag)
            m.add_hint(flag, all(tuple(sorted(code[v][1])) == pair for v,pair in zip(nodes,recipe)))
            for v, pair in zip(nodes,recipe):
                for j,s in enumerate(pair):
                    patterns.setdefault((v,j), defaultdict(list))[s].append(flag)
        m.add_exactly_one(flags)

replicas = defaultdict(list)
for v in sorted(incoming | set(inside)):
    replicas[roots[v]].append(v)
reads = defaultdict(list)
priced = defaultdict(list)
routing = {}
for i in inside:
    src = code[i][1]
    if (i,0) in patterns:
        src = tuple(sorted(src))
    for j, s in enumerate(src):
        branches = patterns.get((i,j))
        candidates = list(branches) if branches else (
            [v for v in replicas[roots[s]] if v != i and (v not in pos or bounds[v][0] < bounds[i][1])]
            if (args.route and (not args.route_mutable or bounds[i][0] != bounds[i][1])
                and (not args.route_roots or roots[s] in args.route_roots))
                or any(v in keep for v in replicas[roots[s]])
                or (relay is not None and roots[s] == roots[relay]) else [s])
        assert s in candidates
        options = {}
        for v in candidates:
            take = m.new_bool_var(f'r{i}_{j}_{v}') if len(candidates) > 1 or i in keep or v in keep else None
            options[v] = take
            if take is not None:
                m.add_hint(take, v == s)
            if branches:
                m.add(sum(branches[v]) == (1 if take is None else take))
            if v in keep:
                m.add_implication(take,keep[v])
            if v in pos:
                dep = m.add(pos[v] < pos[i])
                if take is not None:
                    dep.only_enforce_if(take)
            reads[v].append((i,take))
            if not branches:
                priced[v].append((i,take))
        if all(take is not None for take in options.values()):
            m.add(sum(options.values()) == keep.get(i,1))
        routing[i,j] = options
        if i-32 in args.relay_users and roots[s] == roots[relay]:
            if relay not in options:
                m.add(False)
            elif options[relay] is not None:
                m.add(options[relay] == 1)

fixed = {v:addrs[v] for v in sorted((set(reads) & incoming) | physical_out | (outgoing & incoming) | {v+32 for v in args.fixed_home})}
sealed = {a for v,a in fixed.items() if v in incoming and v in outgoing}
assert not args.compress_exit or (args.recolor_exit and args.cut is None)
pinned = set() if args.compress_exit else set(fixed.values())-sealed
if args.cut is not None and args.cut_address not in sealed:
    pinned.add(args.cut_address)
groups = [(a,) for a in sorted(pinned)]
for t in range(1, 8):
    pool = tuple(a for a in range((t-1)**2+1,t*t+1) if a not in pinned|sealed)
    if pool:
        groups.append(pool)
membership, life, intervals, budget = {}, {}, defaultdict(list), defaultdict(list)
charges = []
promotions = []
color_changes = []
limits = {op+32:(lo,hi) for op,lo,hi in args.retier}
def before(v, g):
    if v not in pos:
        return True
    lo, hi = bounds[v]
    if g < lo:
        return False
    if g >= hi:
        return True
    if (v,g) not in comparisons:
        bit = m.new_bool_var(f'b{v}_{g}')
        m.add(pos[v] <= g).only_enforce_if(bit)
        m.add(pos[v] > g).only_enforce_if(~bit)
        comparisons[v,g] = bit
    return comparisons[v,g]
comparisons = {}

def negate(a):
    return not a if isinstance(a,bool) else ~a

def disjunction(bits):
    if any(b is True for b in bits):
        return True
    bits = [b for b in bits if b is not False]
    if not bits:
        return False
    if len(bits) == 1:
        return bits[0]
    x = m.new_bool_var('')
    m.add_bool_or(bits).only_enforce_if(x)
    for b in bits:
        m.add_implication(b,x)
    return x

def conjunction(a,b):
    if isinstance(a,bool):
        return b if a else False
    if isinstance(b,bool):
        return a if b else False
    x = m.new_bool_var('')
    m.add_bool_and([a,b]).only_enforce_if(x)
    m.add_bool_or([~a,~b,x])
    return x

for v in sorted(set(inside)|set(fixed)):
    if v in incoming and v in outgoing:
        membership[v] = {}
        charges.extend(tier(addrs[v])*(1 if take is None else take) for _,take in priced[v])
        charges.append(tier(addrs[v])*static_tree[v])
        if args.recolor_exit and v in output:
            charges.append(tier(addrs[v]))
        continue
    if v in fixed:
        membership[v] = {next(k for k,g in enumerate(groups) if fixed[v] in g): True}
    else:
        membership[v] = {k:m.new_bool_var(f'c{v}_{k}') for k,g in enumerate(groups)
                         if abs(tier(addrs[v])-tier(g[0])) <= args.tier_band
                         and limits.get(v,(1,7))[0] <= tier(g[0]) <= limits.get(v,(1,7))[1]
                         and (not args.no_exit_spill or v not in output or tier(g[0]) <= 4)
                         and (not args.preserve_exit_tier or v not in output or tier(g[0]) == tier(addrs[v]))}
        m.add(sum(membership[v].values()) == keep.get(v,1))
        for k, c in membership[v].items():
            m.add_hint(c, addrs[v] in groups[k])
    start = pos.get(v, 0)
    terms = [start+1] if v in pos else [0]
    for u,take in reads[v]:
        if take is None:
            terms.append(pos[u])
        else:
            end_read = m.new_int_var(0,H-1,'')
            m.add(end_read == pos[u]).only_enforce_if(take)
            m.add(end_read == 0).only_enforce_if(~take)
            terms.append(end_read)
    end = H if v in outgoing else m.new_int_var(0,H,f'e{v}')
    if v not in outgoing:
        m.add_max_equality(end, terms)
    life[v] = start,end
    if args.interval:
        duration = m.new_int_var(0,H,'')
        m.add(duration == end-start)
        for k,c in membership[v].items():
            iv = (m.new_interval_var(start,duration,end,'') if c is True else
                  m.new_optional_interval_var(start,duration,end,c,''))
            intervals[k].append(iv)
    else:
        for g in range(H):
            born = before(v,g)
            if born is False:
                continue
            if v in outgoing or (v in pos and g == bounds[v][0] and bounds[v][0] == bounds[v][1]):
                reaches = True
            elif all(bounds[u][1] <= g for u,_ in reads[v]) and (v not in pos or bounds[v][1] < g):
                continue
            elif args.direct_live:
                events = [negate(before(v,g-1))] if v in pos else []
                for u,take in reads[v]:
                    future = negate(before(u,g))
                    events.append(future if take is None else conjunction(take,future))
                reaches = disjunction(events)
            else:
                reaches = m.new_bool_var(f'e{v}_{g}')
                m.add(end > g).only_enforce_if(reaches)
                m.add(end <= g).only_enforce_if(~reaches)
            live = conjunction(born,reaches)
            for k,c in membership[v].items():
                occupies = conjunction(c,live)
                if occupies is not False:
                    budget[k,g].append(1 if occupies is True else occupies)
    counts = static_tree[v]+sum(1 if take is None else take for _,take in priced[v])
    counts += int(args.recolor_exit and v in output)
    if v in fixed:
        charges.append(tier(fixed[v])*counts)
    else:
        for k,c in membership[v].items():
            if isinstance(counts,int):
                color = tier(groups[k][0])
                charges.append(color*c*counts)
                old = tier(addrs[v])
                if color > old:
                    promotions.append((color-old)*c*counts)
                if color != old and counts > 0:
                    color_changes.append(c)
            elif len(priced[v]) or static_tree[v]:
                q = m.new_int_var(0,len(reads[v]),'')
                m.add(q == counts).only_enforce_if(c)
                m.add(q == 0).only_enforce_if(~c)
                charges.append(tier(groups[k][0])*q)
for (k,g), occupancy in budget.items():
    if len(occupancy) > len(groups[k]):
        m.add(sum(occupancy) <= len(groups[k]))
for k, ivs in intervals.items():
    m.add_cumulative(ivs, [1]*len(ivs), len(groups[k]))
if args.cut is not None:
    g = args.cut-left+32-1
    assert 0 <= g < H
    candidates = {}
    if args.cut_address in sealed:
        candidates[next(v for v in incoming & outgoing if addrs[v] == args.cut_address)] = True
    else:
        k = groups.index((args.cut_address,))
        for v, (start,end) in life.items():
            c = membership[v].get(k,False)
            born = before(v,g)
            if c is False or born is False:
                continue
            if v not in outgoing and all(bounds[u][1] <= g for u,_ in reads[v]) and (
                    v not in pos or bounds[v][1] < g):
                continue
            reach = True if v in outgoing else m.new_bool_var(f'cut_end{v}')
            if reach is not True:
                m.add(end > g).only_enforce_if(reach)
                m.add(end <= g).only_enforce_if(~reach)
            candidates[v] = conjunction(conjunction(c,born),reach)
    if args.list_cut:
        print('cut owners:', [v-32 for v in candidates],flush=True)
    if args.cut_owner is not None:
        if args.cut_owner == -100:
            m.add(sum(candidates.values()) == 0)
        else:
            m.add(candidates.get(args.cut_owner+32,False) == 1)
if args.promotions is not None:
    assert not (args.route or args.tree or keep or args.relay)
    m.add(sum(promotions) <= args.promotions)
if args.changed is not None:
    m.add(sum(color_changes) >= args.changed)
score = outside_cost+sum(charges)
m.add(score <= args.cap)
if args.exit_savings_only:
    assert args.recolor_exit
    m.add(score <= 664)
    exit_cost = 0
    for v in output:
        if v in fixed:
            exit_cost += tier(fixed[v])
        else:
            exit_cost += sum(tier(groups[k][0])*c for k,c in membership[v].items())
    m.add(score-exit_cost <= score0-sum(tier(addrs[v]) for v in output))
m.minimize(score)

class Emit(cp_model.CpSolverSolutionCallback):
    def on_solution_callback(self):
        color = fixed.copy()
        for k,group in enumerate(groups):
            free = dict.fromkeys(group,0)
            vals = []
            for v,(start,end) in life.items():
                if k in membership[v] and self.value(membership[v][k]):
                    a,b = self.value(start),self.value(end)
                    if a<b:
                        vals.append((a,b,v))
            for a,b,v in sorted(vals, key=lambda interval:(interval[0],interval[2] not in fixed,interval[1])):
                c = fixed[v] if v in fixed else next(c for c in free if free[c]<=a)
                assert free[c] <= a
                color[v] = c
                free[c] = b
        trace = []
        for v in sorted(inside,key=lambda v:self.value(pos[v])):
            if v in keep and not self.value(keep[v]):
                continue
            op, src = code[v]
            actual = [next(s for s,take in routing[v,j].items() if take is None or self.value(take))
                      for j in range(len(src))]
            trace.append(op+' '+','.join(map(str,[color[v]]+[color[s] for s in actual])))
        suffix = lines[args.right+1:]
        if args.recolor_exit:
            suffix = [','.join(str(color[v]) for v in output)]
        ir = '\n'.join(lines[:args.left+1]+trace+suffix)+'\n'
        actual = matmul.score_4x4(ir)
        assert actual == round(self.objective_value)
        Path(args.output).write_text(ir)
        print(f'canonical={actual}, bound={self.best_objective_bound}',flush=True)

s = cp_model.CpSolver()
s.parameters.max_time_in_seconds = args.seconds
s.parameters.num_workers = args.workers
s.parameters.random_seed = 339
s.parameters.linearization_level = args.linear
print(f'window={args.left}:{args.right} original_cost={score0-outside_cost}',flush=True)
if args.complete_hint:
    hint = cp_model.CpSolver()
    hint.parameters.max_time_in_seconds = 5
    hint.parameters.fix_variables_to_their_hinted_value = True
    hint.parameters.num_workers = 1
    hstatus = hint.solve(m)
    print('hint', hint.status_name(hstatus),flush=True)
    if hstatus in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        m.clear_hints()
        for k in range(len(m.proto.variables)):
            variable = m.get_int_var_from_proto_index(k)
            m.add_hint(variable,hint.value(variable))
if args.lns:
    s.parameters.use_lns_only = True
status = s.solve(m, Emit())
print(s.status_name(status),s.best_objective_bound,s.num_branches,s.wall_time,flush=True)
