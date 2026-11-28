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
p.add_argument('--drop', type=int, default=0)
p.add_argument('--interval', action='store_true')
p.add_argument('--tier-band', type=int, default=7)
p.add_argument('--order', choices=['mul', 'copy'])
p.add_argument('--swapped', type=int, nargs=2)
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
H = len(inside)
incoming = set(dict(zip(addrs[:left], range(left))).values())
outgoing = set(output)
outgoing.update(s for i in code if i >= right for s in code[i][1])
outgoing = {v for v in outgoing if v < right}
assert outgoing <= (incoming | set(inside))
tier = lambda a: isqrt(a-1)+1
score0 = matmul.score_4x4('\n'.join(lines)+'\n')
outside_cost = score0-sum(tier(addrs[s]) for i in inside for s in code[i][1])
m = cp_model.CpModel()
pos, bounds = {}, {}
for i in inside:
    lo = max(0, i-left-args.band)
    hi = min(H-1, i-left+args.band)
    if i < args.active+32:
        lo = hi = i-left
    bounds[i] = lo, hi
    pos[i] = m.new_int_var(lo, hi, f'p{i}')
    m.add_hint(pos[i], i-left)
m.add_all_different(list(pos.values()))
if args.order:
    ordered = [i for i in inside if code[i][0] == args.order]
    for a,b in zip(ordered, ordered[1:]):
        m.add(pos[a] < pos[b])
if args.swapped:
    a,b = (i+32 for i in args.swapped)
    m.add(pos[a] > pos[b])
users = defaultdict(list)
for i, (_, src) in code.items():
    for s in src:
        users[s].append(i)
patterns = {}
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
        if len(nodes) <= 1:
            continue
        covered.update(nodes)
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
routing = {}
for i in inside:
    src = code[i][1]
    if (i,0) in patterns:
        src = tuple(sorted(src))
    for j, s in enumerate(src):
        branches = patterns.get((i,j))
        candidates = list(branches) if branches else (
            [v for v in replicas[roots[s]] if v != i and (v not in pos or bounds[v][0] < bounds[i][1])]
            if args.route else [s])
        assert s in candidates
        options = {}
        for v in candidates:
            take = m.new_bool_var(f'r{i}_{j}_{v}') if len(candidates) > 1 else None
            options[v] = take
            if take is not None:
                m.add_hint(take, v == s)
            if branches:
                m.add(sum(branches[v]) == (1 if take is None else take))
            if v in pos:
                dep = m.add(pos[v] < pos[i])
                if take is not None:
                    dep.only_enforce_if(take)
            reads[v].append((i,take))
        if len(options) > 1:
            m.add_exactly_one(list(options.values()))
        routing[i,j] = options

fixed = {v:addrs[v] for v in sorted((set(reads) & incoming) | outgoing)}
sealed = {a for v,a in fixed.items() if v in incoming and v in outgoing}
pinned = set(fixed.values())-sealed
groups = [(a,) for a in sorted(pinned)]
for t in range(1, 8):
    pool = tuple(a for a in range((t-1)**2+1,t*t+1) if a not in pinned|sealed)
    if pool:
        groups.append(pool)
membership, life, intervals, budget = {}, {}, defaultdict(list), defaultdict(list)
charges = []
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
        charges.extend(tier(addrs[v])*(1 if take is None else take) for _,take in reads[v])
        continue
    if v in fixed:
        membership[v] = {groups.index((fixed[v],)): True}
    else:
        membership[v] = {k:m.new_bool_var(f'c{v}_{k}') for k,g in enumerate(groups)
                         if abs(tier(addrs[v])-tier(g[0])) <= args.tier_band}
        m.add_exactly_one(list(membership[v].values()))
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
            else:
                reaches = m.new_bool_var(f'e{v}_{g}')
                m.add(end > g).only_enforce_if(reaches)
                m.add(end <= g).only_enforce_if(~reaches)
            live = conjunction(born,reaches)
            for k,c in membership[v].items():
                occupies = conjunction(c,live)
                if occupies is not False:
                    budget[k,g].append(1 if occupies is True else occupies)
    counts = sum(1 if take is None else take for _,take in reads[v])
    if v in fixed:
        charges.append(tier(fixed[v])*counts)
    else:
        for k,c in membership[v].items():
            if isinstance(counts,int):
                charges.append(tier(groups[k][0])*c*counts)
            elif len(reads[v]):
                q = m.new_int_var(0,len(reads[v]),'')
                m.add(q == counts).only_enforce_if(c)
                m.add(q == 0).only_enforce_if(~c)
                charges.append(tier(groups[k][0])*q)
for (k,g), occupancy in budget.items():
    if len(occupancy) > len(groups[k]):
        m.add(sum(occupancy) <= len(groups[k]))
for k, ivs in intervals.items():
    m.add_cumulative(ivs, [1]*len(ivs), len(groups[k]))
score = outside_cost+sum(charges)
m.add(score <= args.cap)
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
            for a,b,v in sorted(vals):
                c = next(c for c in free if free[c]<=a)
                color[v] = c
                free[c] = b
        trace = []
        for v in sorted(inside,key=lambda v:self.value(pos[v])):
            op, src = code[v]
            actual = [next(s for s,take in routing[v,j].items() if take is None or self.value(take))
                      for j in range(len(src))]
            trace.append(op+' '+','.join(map(str,[color[v]]+[color[s] for s in actual])))
        ir = '\n'.join(lines[:args.left+1]+trace+lines[args.right+1:])+'\n'
        actual = matmul.score_4x4(ir)
        assert actual == round(self.objective_value)
        Path(args.output).write_text(ir)
        print(f'canonical={actual}, bound={self.best_objective_bound}',flush=True)

s = cp_model.CpSolver()
s.parameters.max_time_in_seconds = args.seconds
s.parameters.num_workers = args.workers
s.parameters.random_seed = 339
print(f'window={args.left}:{args.right} original_cost={score0-outside_cost}',flush=True)
status = s.solve(m, Emit())
print(s.status_name(status),s.best_objective_bound,s.num_branches,s.wall_time,flush=True)
