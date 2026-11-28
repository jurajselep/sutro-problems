"""Replay earliest-gap dominance directly on the placed witness."""
import argparse
from pathlib import Path

from beam import ea, span
from audit import pressure

WORK = Path(__file__).resolve().parent


def solve(raw, band):
    pg, addresses = ea.parse_ir_to_ssa(raw)
    tiers = {v:ea.addr_cost(a) for v,a in addresses.items()}
    ops = list(pg.ops)
    moves = []
    for addition in pg.ops:
        if addition.code!='add' or all(tiers[v]!=tiers[addition.dest] for v in addition.srcs):
            continue
        indices = {op.dest:i for i,op in enumerate(ops)}
        old = indices[addition.dest]
        earliest = max(indices[v] for v in addition.srcs)+1
        before = [i+1 for i in range(earliest,old) if ops[i].code!='add']
        if len(before)>band:
            earliest = before[-band-1]
        if earliest<old:
            moves.append((addition.dest,old-earliest))
            ops.insert(earliest,ops.pop(old))
    out = ea.canonicalize_ssa(ea.SSAProgram(ops,pg.outputs))
    remap = {op.dest:old.dest for op,old in zip(out.ops,ops)}
    colours = [tiers[remap.get(v,v)] for v in range(32+len(ops))]
    nv,b,d,w,_,_ = ea.extract_liveness_and_cliques(out)
    fixed = ea.color_tiers_fast(nv,b,d,w,colours)
    preserved = ea.verify_and_score_ir(ea.emit_ir_from_ssa(out,fixed))
    assert preserved==ea.verify_and_score_ir(raw)
    place,cost,exact = ea.solve_tier_exact(out,max_tier=8,time_limit=4)
    assert place and cost<=preserved
    print('moves',moves,'cost',cost,exact,'span',span(out),'pressure',pressure(out,range(16)),flush=True)
    return ea.emit_ir_from_ssa(out,place)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--anchor',default='balanced-checkpoint.ir')
    p.add_argument('--band',type=int,default=200)
    p.add_argument('--steps',type=int,default=1)
    p.add_argument('--output',default='push.ir')
    a=p.parse_args()
    ir = (WORK/a.anchor).read_text()
    seen = {ir}
    for _ in range(a.steps):
        ir = solve(ir,a.band)
        if ir in seen:
            break
        seen.add(ir)
    (WORK/a.output).write_text(ir)
