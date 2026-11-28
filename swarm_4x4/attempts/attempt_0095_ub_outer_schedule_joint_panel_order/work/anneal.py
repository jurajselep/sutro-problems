"""Encode the fixed skeleton for physical annealing and validate replays."""
import argparse
from pathlib import Path
import subprocess

from anchors import signature
from panel_search import W, ea, PanelSearch


def run(args):
    raw = args.anchor.read_text()
    search = PanelSearch(raw)
    n, birth, end, reads, _, _ = ea.extract_liveness_and_cliques(search.base)
    tier = [ea.addr_cost(search.address[v]) for v in range(n)]
    scale=2
    settings = [[n,scale*(len(search.base.ops)+1)]]
    settings += [list(a+b+c) for a,b,c in ea.ALL_15_TREES]
    settings += [[orig[0],*row] for orig,row in zip(search.original,search.rows)]
    settings += [[b*scale,e*scale,t,r] for b,e,t,r in zip(birth,end,tier,reads)]
    prefix = W / args.prefix
    subprocess.run([str(W/args.binary),str(args.seed),str(args.cycles),str(args.steps),str(prefix)],
                   input=''.join(' '.join(map(str,line))+'\n' for line in settings),text=True,check=True)
    state = prefix.with_suffix('.state')
    if not state.exists():
        return
    score_line, trees_line, *vals = state.read_text().splitlines()
    score, area = map(int,score_line.split())
    trees = list(map(int,trees_line.split()))
    times,tiers = zip(*(tuple(map(int,s.split())) for s in vals))
    ops = {op.dest: op for op in search.base.ops}
    for row,tree in zip(search.rows,trees):
        for j,(a,b) in enumerate(ea.ALL_15_TREES[tree],4):
            ops[row[j]]=ea.SSAOp('add',row[j],(row[a],row[b]))
    order = sorted(ops,key=lambda v:times[v])
    assert len({times[v] for v in order}) == len(order)
    assert all(all(times[s]<times[v] for s in ops[v].srcs) for v in order)
    program=ea.canonicalize_ssa(ea.SSAProgram([ops[v] for v in order],search.base.outputs))
    assert signature(program)==signature(search.base)
    n,b,e,r,_,_=ea.extract_liveness_and_cliques(program)
    placement=ea.color_tiers_fast(n,b,e,r,tiers[:32]+tuple(tiers[v] for v in order))
    ir=ea.emit_ir_from_ssa(program,placement)
    assert ea.verify_and_score_ir(ir)==score
    assignment, exact, optimum=ea.solve_tier_exact(program, time_limit=1.0)
    if assignment:
        placed=ea.emit_ir_from_ssa(program,assignment)
        assert ea.verify_and_score_ir(placed)==exact
        if exact < score:
            ir,score=placed,exact
    (W/f'{args.prefix}_{score}.ir').write_text(ir)
    print('replay',args.anchor.name,score,'exact',exact,optimum,'area',area,flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--anchor',type=Path,default=W/'control.ir')
    p.add_argument('--binary',default='anneal')
    p.add_argument('--seed',type=int,default=95)
    p.add_argument('--cycles',type=int,default=12)
    p.add_argument('--steps',type=int,default=140000)
    p.add_argument('--prefix',default='anneal')
    run(p.parse_args())
