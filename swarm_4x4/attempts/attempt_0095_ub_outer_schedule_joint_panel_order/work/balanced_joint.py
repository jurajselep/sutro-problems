"""Combine balanced tree placements discovered adjacent to the late panel."""
import argparse
from collections import Counter
from itertools import combinations, product
import time

from pair_catalog import variants
from panel_search import W, ea, PanelSearch


def run(args):
    search=PanelSearch((W/'pair_control_665.ir').read_text())
    seen=set()
    scores=Counter()
    options={}
    initial=search.original
    best=(665,search.pressure(initial),0)
    started=time.monotonic()

    def check(chosen, single=False):
        nonlocal best
        settings=list(initial)
        for c,option in chosen:
            settings[c]=option
        settings=tuple(settings)
        prog=search.build(settings)
        key=tuple((o.code,tuple(sorted(o.srcs))) for o in prog.ops),prog.outputs
        if key in seen:
            return
        seen.add(key)
        pressure=search.pressure(settings)
        retain_ties=single or (pressure,-len(chosen)) < best[1:]
        placement,cost,optimum=ea.solve_tier_exact(
            prog,cutoff=best[0]+int(retain_ties),time_limit=.35)
        scores[(single,cost if cost<=666 else 'higher')]+=1
        if not placement:
            return
        rank=(cost,pressure,-len(chosen))
        if rank<best:
            ir=ea.emit_ir_from_ssa(prog,placement)
            assert cost==ea.verify_and_score_ir(ir)
            best=rank
            (W/f'balanced_joint_{cost}.ir').write_text(ir)
            print('best',rank,[c for c,_ in chosen],optimum,flush=True)
        return cost,pressure

    for c in range(16):
        if initial[c][0]<3:
            continue
        accepted=[]
        for option in variants(search,c):
            if option[0]>=3:
                break
            rank=check([(c,option)],True)
            if rank is not None:
                accepted.append((*rank,option))
        choices=sorted(accepted)
        if choices:
            options[c]=[option for _,_,option in choices[:4]]
        print('single',c,len(accepted),flush=True)

    def run_sets(groups, width):
        for outputs in groups:
            for choices in product(*(options[c][:width] for c in outputs)):
                if time.monotonic()-started>args.seconds or best[0]<665:
                    return False
                check(list(zip(outputs,choices)))
        return True

    for length in range(2,len(options)+1):
        if not run_sets(combinations(options,length),1):
            break
    for width in (2,3,4):
        if not run_sets(combinations(options,2),width):
            break
    run_sets(combinations(options,3),3)
    print('done',len(seen),dict(scores),flush=True)


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--seconds',type=int,default=70)
    run(cli.parse_args())
