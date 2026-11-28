"""Solve the complete interval allocation of a jointly priced route menu."""
import argparse
from collections import defaultdict
from pathlib import Path

from ortools.sat.python import cp_model
from paired_price import SCALE, Screen, canonical, screen_pairs, ea, input_routes

HERE = Path(__file__).resolve().parent
STRIDE = 6
CAPS = (1,3,5,7,9,11,13,15)

def solve(program, screen, roots, candidates, cap, phase, seconds, out):
    _, copies, uses = input_routes(program)
    removed = {i for root in roots for i in copies[root]}
    varied = set(roots) | {program.ops[i].dest for i in removed}
    timeline = [i*STRIDE+5 for i in range(len(program.ops)+1)]
    # Virtual timeline gives each root two ordered slots per original gap.
    order = [[1+i for i,x in enumerate(phase) if int(x)==k] for k in range(2)]
    m = cp_model.CpModel()
    bins = defaultdict(list)
    terms = []
    reduced = []
    price = screen.prefixes[0]
    offset = screen.offsets[0] - sum(
        min(price[e] - price[b] + SCALE * n * screen.tier)
        for b,e,n in zip(screen.b,screen.e,screen.r)
    )

    def project(t):
        gap,slot = divmod(t,STRIDE)
        return gap + (slot==5)

    def prices_at(b,e,n):
        return tuple(map(int,price[project(e)]-price[project(b)] + n*SCALE*screen.tier))
    tiers = {}
    variables = {}
    birth = dict.fromkeys(range(32),0)
    read = defaultdict(list)
    for i,op in enumerate(program.ops):
        if i not in removed:
            birth[op.dest] = timeline[i]
            for v in op.srcs:
                read[v].append(timeline[i])
    for v in program.outputs:
        read[v].append(timeline[-1])

    def add_value(v, b, e, d, n, route=None, row_prices=None):
        nonlocal offset
        switches = [m.new_bool_var(f'tier_{v}_{t}') for t in range(1,9)]
        tiers[v] = switches
        present = m.new_bool_var(f'present_{v}')
        if isinstance(n,int):
            m.add(present==int(n>0))
        else:
            m.add(n>=1).only_enforce_if(present)
            m.add(n==0).only_enforce_if(present.Not())
        m.add(sum(switches)==present)
        if row_prices is None:
            row_prices = [prices_at(b,e,n)]
        minimum = min(min(row) for row in row_prices)
        offset += minimum
        for t, chosen in enumerate(switches,1):
            prices = [row[t-1]-minimum for row in row_prices]
            if min(prices)==max(prices):
                reduced.append(prices[0]*chosen)
            else:
                target = m.new_int_var(min(prices),max(prices),f'reduced_{v}_{t}')
                m.add_element(route,prices,target)
                pay = m.new_int_var(0,max(prices),f'reduced_pay_{v}_{t}')
                m.add(pay==target).only_enforce_if(chosen)
                m.add(pay==0).only_enforce_if(chosen.Not())
                reduced.append(pay)
            interval = m.new_optional_interval_var(b,d,e,chosen,f'live_{v}_{t}')
            bins[t].append(interval)
            if isinstance(n,int):
                terms.append(t*n*chosen)
            else:
                pay = m.new_int_var(0,5,f'cost_{v}_{t}')
                m.add(pay==n).only_enforce_if(chosen)
                m.add(pay==0).only_enforce_if(chosen.Not())
                terms.append(t*pay)

    for v,b in birth.items():
        if v not in varied:
            if not read[v]:
                continue
            e = max(read[v])
            add_value(v,b,e,e-b,len(read[v]))

    link = []
    route_index = []
    options = [sorted({pair[k+1] for pair in candidates}) for k in range(2)]
    for k,r in enumerate(roots):
        choices = {row:i for i,row in enumerate(options[k])}
        route = m.new_int_var(0,len(choices)-1,f'route_{r}')
        route_index.append(route)
        link.append(choices)
        hold = []
        for vector in options[k]:
            count,*rest = map(int,vector)
            part = rest[-4:]
            cuts = [x*STRIDE+order[k][j] for j,x in enumerate(rest[:count])]
            events = [(0,0,0,0) for _ in range(3)]
            for z in range(count+1):
                b = cuts[z-1] if z else 0
                reads = [timeline[pos] for (pos,_),j in zip(uses[r],part) if j==z]
                if z<count:
                    reads.append(cuts[z])
                e = max(reads)
                events[z] = b,e,e-b,len(reads)
            hold.append([x for event in events for x in event])
        for z in range(3):
            bounds = list(zip(*(row[4*z:4*z+4] for row in hold)))
            args = []
            for col,column in enumerate(bounds):
                lo,hi=min(column),max(column)
                if lo==hi:
                    args.append(lo)
                else:
                    var = m.new_int_var(lo,hi,f'life_{r}_{z}_{col}')
                    m.add_element(route,column,var)
                    args.append(var)
            name = r if z==0 else 32+len(program.ops)+r*2+z-1
            add_value(name,*args, route,
                      [prices_at(row[4*z],row[4*z+1],row[4*z+3]) for row in hold])
            variables[r,z] = name
    m.add_allowed_assignments(route_index,[(link[0][p[1]],link[1][p[2]]) for p in candidates])
    for t,items in bins.items():
        m.add_cumulative(items,[1]*len(items),CAPS[t-1])
    cost = sum(terms)
    m.add(cost<=cap)
    m.add(sum(reduced)<=cap*SCALE-offset)
    m.minimize(cost)
    solver=cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=seconds
    solver.parameters.num_search_workers=2
    solver.parameters.random_seed=213
    status=solver.solve(m)
    print('joint',roots,phase,tuple(map(len,options)),len(candidates),
          solver.status_name(status),'objective',solver.objective_value,
          'bound',solver.best_objective_bound,'seconds',solver.wall_time,flush=True)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return None
    slots = defaultdict(list)
    substitutions = {}
    for k,r in enumerate(roots):
        count,*rest = map(int,options[k][solver.value(route_index[k])])
        print('route',r,count,rest,flush=True)
        for j,g in enumerate(rest[:count]):
            vals = variables[r,j+1],(variables[r,j],)
            slots[g].append((order[k][j],ea.SSAOp('copy',*vals)))
        for use,j in zip(uses[r],rest[-4:]):
            substitutions[use]=variables[r,j]
    ops = []
    for i,op in enumerate(program.ops):
        ops.extend(copy for _,copy in sorted(slots[i]))
        if i not in removed:
            ops.append(ea.SSAOp(op.code,op.dest,
                       tuple(substitutions.get((i,k),v) for k,v in enumerate(op.srcs))))
    compact = ea.canonicalize_ssa(ea.SSAProgram(ops,program.outputs))
    addr, score, exact = ea.solve_tier_exact(compact,cutoff=cap+1,max_tier=8,time_limit=3)
    assert addr is not None and score<=solver.objective_value
    ir=ea.emit_ir_from_ssa(compact,addr)
    assert ea.verify_and_score_ir(ir)==score
    out.write_text(ir)
    print('reallocated',score,exact,flush=True)
    return score

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--roots',nargs=2,type=int,default=[30,31])
    ap.add_argument('--move',nargs=2,type=int)
    ap.add_argument('--radius',type=int,default=200)
    ap.add_argument('--mode',choices=['all-served','relay-served','transport'],default='relay-served')
    ap.add_argument('--phase',default='0011')
    ap.add_argument('--cap',type=int,default=664)
    ap.add_argument('--seconds',type=float,default=30)
    ap.add_argument('--label',default='exact_pair')
    args=ap.parse_args()
    program,_=ea.parse_ir_to_ssa((HERE/'control.ir').read_text())
    if args.move:
        program=canonical(program,*args.move)
        assert program is not None
    screen = Screen(program,8)
    total,candidates=screen_pairs(screen,args.roots,args.mode,args.radius,2,args.cap)
    print('projected',total,len(candidates),flush=True)
    if candidates:
        solve(program,screen,args.roots,candidates,args.cap,args.phase,args.seconds,HERE/(args.label+'.ir'))

if __name__=='__main__':
    main()
