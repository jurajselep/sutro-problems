"""Build tier-forest inputs and exactly replay native witnesses."""
import argparse
from pathlib import Path
import subprocess

from forest import ea, WORK, Panel


def encode(panel, extra, file):
    prog = ea.canonicalize_ssa(ea.SSAProgram(panel.fixed, [
        x for i, x in enumerate(panel.final) if i not in panel.outputs
    ] + list(panel.ids.values())))
    assert len(prog.ops) == len(panel.fixed)
    mapping = {new.dest: old.dest for new, old in zip(prog.ops, panel.fixed)}
    mapping.update({i:i for i in range(32)})
    _, births, ends, reads, _, _ = ea.extract_liveness_and_cliques(prog)
    location = {mapping[v]: (births[v], ends[v], reads[v]) for v in mapping}
    # Selected products have their consumer removed from the fixed skeleton.
    products = {v: (j, m) for (j,m),v in panel.ids.items()}
    tiers = {v: ea.addr_cost(a) for v,a in panel.address.items()}
    fixed = [v for v in location if v not in products and v not in extra]
    fixed_cost = sum(tiers[v] * location[v][2] for v in fixed)
    cap = [2*i - 1 for i in range(1, 9)]
    period = len(panel.fixed)
    with file.open('w') as f:
        print(len(panel.outputs), len(extra), period, fixed_cost, file=f)
        for v in extra:
            b,e,r = location[v]
            print(b,e,r,tiers[v],v,file=f)
        for j,c in enumerate(panel.outputs):
            ref = [panel.original_slots[c][i] for i in range(3)]
            masks = sum(1 << m for m in panel.original_masks[c])
            print(*ref,masks,tiers[panel.final[c]],file=f)
        for g in range(period+1):
            spare = cap.copy()
            for v in fixed:
                b,e,_ = location[v]
                if b <= g < e:
                    spare[tiers[v]-1] -= 1
            j,m = panel.ready.get(g, (-1,0))
            old_tier = tiers[panel.ids[j,m]] if j >= 0 else 0
            print(*spare, j, m, old_tier, file=f)
    return location


def replay(panel, extra, line):
    cost, moves = line.strip().split(':')
    cost = int(cost)
    ids = panel.ids.copy()
    schedule = {}
    tiers = {v: ea.addr_cost(a) for v,a in panel.address.items()}
    changed = []
    for idx, token in enumerate(moves.split()):
        g,j,a,b,tier = map(int, token.split(','))
        if j < 0:
            tiers[extra[a]] = tier
        elif b == 0:
            tiers[ids[j,a]] = tier
        else:
            m = a | b
            v = panel.final[panel.outputs[j]] if m == 15 else 200 + idx
            schedule.setdefault(g, []).append(ea.SSAOp('add',v,(ids[j,a],ids[j,b])))
            ids[j,m] = v
            tiers[v] = tier
            changed.append((g,j,a,b))
    steps = []
    for g,op in enumerate(panel.fixed, 1):
        steps.append(op)
        steps.extend(schedule.get(g, ()))
    prog = ea.canonicalize_ssa(ea.SSAProgram(steps,panel.final))
    n,b,e,r,_,_ = ea.extract_liveness_and_cliques(prog)
    assigned = [tiers[i] for i in range(32)] + [tiers[op.dest] for op in steps]
    assert sum(rr*tt for rr,tt in zip(r,assigned)) == cost
    placed = ea.color_tiers_fast(n,b,e,r,assigned)
    ir = ea.emit_ir_from_ssa(prog,placed)
    assert ea.verify_and_score_ir(ir) == cost
    exact_place, best, exact = ea.solve_tier_exact(prog, cutoff=cost+1, max_tier=8, time_limit=2)
    if exact_place:
        ir = ea.emit_ir_from_ssa(prog,exact_place)
        assert ea.verify_and_score_ir(ir) == best
        cost = best
    from types import SimpleNamespace
    return cost, exact, ir, panel.stats(SimpleNamespace(order=changed)), changed


def main(args):
    panel = Panel(args.anchor.read_text(), tuple(map(int,args.panel.split(','))))
    extra = [int(v) for v in args.extra.split(',') if v]
    if args.extra_sem:
        filtered = []
        for tag in args.extra_sem.split(';'):
            name, i, j = tag.split(',')
            matching = [v for v,s in panel.semantic.items() if s == (name,int(i),int(j))]
            filtered.extend(v for v in matching if v not in extra)
        extra += list(dict.fromkeys(filtered))
    if args.list:
        _,b,e,r,_,_ = ea.extract_liveness_and_cliques(panel.program)
        for v,s in panel.semantic.items():
            print(v,(b[v],e[v],r[v]),ea.addr_cost(panel.address[v]),s)
        return
    birth = {op.dest: i for i, op in enumerate(panel.fixed, 1)}
    extra.sort(key=lambda v: birth.get(v, 0))
    inp = WORK / (args.prefix + '.input')
    encode(panel,extra,inp)
    cmd = [str(WORK/'tier_forest'),str(inp),str(args.width),str(args.cutoff),
           str(args.seed),str(args.weight),str(args.changed),str(args.span),str(args.balanced_mask)]
    run = subprocess.run(cmd, check=True, text=True, stdout=subprocess.PIPE)
    (WORK/(args.prefix+'.paths')).write_text(run.stdout)
    best = None
    for line in run.stdout.splitlines():
        cost,exact,ir,stats,moves = replay(panel,extra,line)
        print('replay',cost,exact,stats,moves,flush=True)
        rank = (cost, *stats[:2])
        if best is None or rank < best:
            best = rank
            (WORK/(args.prefix+'_best.ir')).write_text(ir)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--anchor',type=Path,default=WORK/'control.ir')
    p.add_argument('--panel',default='6,10')
    p.add_argument('--extra',default='')
    p.add_argument('--extra-sem',default='')
    p.add_argument('--list',action='store_true')
    p.add_argument('--prefix',default='tier')
    p.add_argument('--width',type=int,default=150)
    p.add_argument('--cutoff',type=int,default=665)
    p.add_argument('--seed',type=int,default=184)
    p.add_argument('--weight',type=float,default=.03)
    p.add_argument('--balanced-mask',type=int,default=0)
    p.add_argument('--span',type=int,default=-1)
    p.add_argument('--changed',type=int,default=1,help='Minimum number of changed trees')
    main(p.parse_args())
