"""Jointly schedule the merged capture and choose routes for its competitors."""
import argparse
from collections import defaultdict
from pathlib import Path

from ortools.sat.python import cp_model

from coalesce import ea, graph, valid


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('seed',type=Path)
    ap.add_argument('--left',type=int,default=81)
    ap.add_argument('--right',type=int,default=100)
    ap.add_argument('--radius',type=int,default=7)
    ap.add_argument('--seconds',type=float,default=72)
    ap.add_argument('--roots',type=int,nargs='+',default=[7,11,15,31])
    ap.add_argument('--freeze-early',action='store_true')
    ap.add_argument('--target',type=int,default=664)
    ap.add_argument('--out',type=Path,required=True)
    opt = ap.parse_args()
    p, ad = ea.parse_ir_to_ssa(opt.seed.read_text())
    ra = graph(p)[0]
    n, births, ends, _, _, _ = ea.extract_liveness_and_cliques(p)
    m = len(p.ops)
    model = cp_model.CpModel()
    positions = [0]*n
    free = []
    for v in range(32,n):
        center = births[v]
        positions[v] = center
        if opt.left <= center <= opt.right:
            var = model.new_int_var(max(opt.left,center-opt.radius),
                                    min(opt.right,center+opt.radius),f'position_{v}')
            model.add_hint(var,center)
            positions[v] = var
            free.append(var)
    model.add_all_different(free)
    tiers = {}
    selectors = {}
    tier_count = 7
    for v in range(n):
        original = ea.addr_cost(ad[v])
        if opt.freeze_early and ends[v] < opt.left-4:
            tiers[v] = original
            selectors[v] = {original: None}
            continue
        flags = {t: model.new_bool_var(f'v{v}_tier{t}') for t in range(1,tier_count+1)}
        model.add_exactly_one(flags.values())
        tiers[v] = sum(t*flag for t,flag in flags.items())
        selectors[v] = flags
        for t,flag in flags.items():
            model.add_hint(flag,int(t == original))

    copies = defaultdict(list)
    for v in range(n):
        if ra[v] in opt.roots:
            copies[ra[v]].append(v)

    users = defaultdict(list)
    operand = {}
    weights = defaultdict(int)
    charges = []

    for o in p.ops:
        dest = o.dest
        pos = positions[dest]
        for j,s in enumerate(o.srcs):
            alternatives = [v for v in copies[ra[s]]
                            if v != dest and (v < 32 or births[v] < max(opt.right+1,births[dest]+1))
                            and (births[dest] >= opt.left or v == s)]
            if len(alternatives) < 2 or o.code not in ('copy','mul'):
                weights[s] += 1
                users[s].append((pos,births[dest]))
                model.add(positions[s] < pos)
                continue
            choice = {}
            for v in alternatives:
                flag = model.new_bool_var(f'use_{dest}_{j}_{v}')
                choice[v] = flag
                model.add(positions[v] < pos).only_enforce_if(flag)
                model.add_hint(flag,int(v==s))
                if isinstance(pos,int):
                    last = pos*flag
                else:
                    last = model.new_int_var(0,m,f'endarc_{dest}_{j}_{v}')
                    model.add(last == pos).only_enforce_if(flag)
                    model.add(last == 0).only_enforce_if(~flag)
                    model.add_hint(last,births[dest] if v==s else 0)
                users[v].append((last,births[dest] if v==s else 0))
                if isinstance(tiers[v],int):
                    charges.append(flag*tiers[v])
                else:
                    cost = model.new_int_var(0,tier_count,f'read_{dest}_{j}_{v}')
                    model.add(cost == tiers[v]).only_enforce_if(flag)
                    model.add(cost == 0).only_enforce_if(~flag)
                    model.add_hint(cost,ea.addr_cost(ad[v]) if v==s else 0)
                    charges.append(cost)
            model.add_exactly_one(choice.values())
            operand[dest,j] = choice

    for v in p.outputs:
        users[v].append((m+1,m+1))
        weights[v] += 1
    intervals = defaultdict(list)
    for v in range(n):
        birth = positions[v]
        records = users[v]
        uses = [x for x,_ in records]
        if all(isinstance(u,int) for u in uses):
            end = max(uses)
        else:
            end = model.new_int_var(1,m+1,f'last_{v}')
            model.add_max_equality(end,uses)
            model.add_hint(end,max(h for _,h in records))
        if isinstance(end,int) and isinstance(birth,int):
            span = end-birth
        else:
            span = model.new_int_var(1,m+1,f'span_{v}')
            model.add(span==end-birth)
            model.add_hint(span,ends[v]-births[v])
        for t,flag in selectors[v].items():
            if flag is None:
                iv = model.new_interval_var(birth,span,end,f'v{v}_iv{t}')
            else:
                iv = model.new_optional_interval_var(birth,span,end,flag,f'v{v}_iv{t}')
            intervals[t].append(iv)
    for t, ivs in intervals.items():
        model.add_cumulative(ivs,[1]*len(ivs),2*t-1)
    cost = sum(weights[v]*tiers[v] for v in range(n))+sum(charges)
    model.add(cost <= opt.target)
    # Feasibility at the strict cap. Leaving tiers outside the window free is an
    # alternative to the pinned experiment, since long-lived competitors cross it.
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = opt.seconds
    s.parameters.num_search_workers = 2
    s.parameters.random_seed = 119
    print('model',opt,model.model_stats(), flush=True)
    status = s.solve(model)
    print(s.response_stats(),flush=True)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return
    order = sorted(p.ops,key=lambda op:s.value(positions[op.dest]))
    newops = []
    newtiers = [s.value(tiers[v]) for v in range(32)]
    for o in order:
        srcs = []
        for j,src in enumerate(o.srcs):
            choices = operand.get((o.dest,j))
            if choices:
                src = next(v for v,flag in choices.items() if s.value(flag))
            srcs.append(src)
        newops.append(ea.SSAOp(o.code,o.dest,tuple(srcs)))
        newtiers.append(s.value(tiers[o.dest]))
    prog = valid(newops,p.outputs)
    assert prog and len(prog.ops)==len(newops)
    nv,b,e,r,_,_ = ea.extract_liveness_and_cliques(prog)
    physical = ea.color_tiers_fast(nv,b,e,r,newtiers)
    ir = ea.emit_ir_from_ssa(prog,physical)
    score = ea.verify_and_score_ir(ir)
    assert score == s.value(cost) <= opt.target
    opt.out.write_text(ir)
    print('verified',score,flush=True)


if __name__ == '__main__':
    main()
