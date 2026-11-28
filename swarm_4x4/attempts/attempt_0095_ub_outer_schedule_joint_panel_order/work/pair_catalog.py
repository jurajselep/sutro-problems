"""Score paired output configurations with timing choices around fixed cuts."""
import argparse
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import random
import time

from panel_search import W, ea, PanelSearch


def variants(search, c):
    row = search.rows[c]
    old_tree,*old_slots = search.original[c]
    by_gap = {g: sorted(p for k,p in search.gaps.values() if k == g)
              for g in range(len(search.fixed)+1)}
    for t, tree in enumerate(ea.ALL_15_TREES):
        for pattern in ((0,0,0),(-1,0,0),(1,0,0),(0,-1,0),(0,1,0),
                        (0,0,-1),(0,0,1),(0,0,2),None):
            for order in (0,1,2):
                ready = [search.gaps[x] for x in row[:4]]
                for i,(a,b) in enumerate(tree):
                    earliest=max(ready[a],ready[b])
                    if pattern is None:
                        gap=earliest[0]
                    else:
                        gap=min(len(search.fixed),max(earliest[0],old_slots[i][0]+pattern[i]))
                    marks=by_gap[gap]
                    if order==0:
                        rank=marks[0]+0.15
                    elif order==1:
                        rank=marks[-1]+0.5
                    else:
                        rank=old_slots[i][1] if gap==old_slots[i][0] else marks[-1]+0.3
                    if gap==earliest[0]:
                        rank=max(rank,earliest[1]+0.025)
                    # Keep independently proposed additions in distinct slots.
                    ready.append((gap,rank+c*.0001))
                yield (t,*ready[4:])


def run(args):
    start=time.monotonic()
    rng=random.Random(95)
    search=PanelSearch(args.anchor.read_text())
    initial=search.original
    seen=set()
    results=Counter()
    choices={}
    anchor_score=ea.verify_and_score_ir(args.anchor.read_text())
    best=anchor_score
    panels=[tuple(map(int,x.split(','))) for x in args.panels.split(';')]

    def score(state, first_pass):
        nonlocal best
        program=search.build(state)
        key=tuple((op.code,tuple(sorted(op.srcs))) for op in program.ops),program.outputs
        if key in seen:
            return None
        seen.add(key)
        assignment, cost, exact = ea.solve_tier_exact(
            program,cutoff=anchor_score+3 if first_pass else anchor_score,
            max_tier=7,time_limit=.25)
        results[(first_pass,cost if cost<=anchor_score+2 else 'over')] += 1
        if assignment and cost < best:
            best=cost
            ir=ea.emit_ir_from_ssa(program,assignment)
            assert ea.verify_and_score_ir(ir)==cost
            (W/f'{args.prefix}_{cost}.ir').write_text(ir)
            print('improved',cost,exact,[i for i in range(16) if state[i]!=initial[i]],flush=True)
        return cost

    for c in dict.fromkeys(c for panel in panels for c in panel):
        ranks=[]
        for option in variants(search,c):
            state=initial[:c]+(option,)+initial[c+1:]
            cost=score(state,True)
            if cost is not None and cost<=anchor_score+2:
                ranks.append((cost,search.pressure(state),option))
        ranks.sort()
        # Preserve at least one representative of every eligible tree before
        # filling the remaining space by score and pressure.
        distinct={}
        for item in ranks:
            distinct.setdefault(item[2][0],item)
        choices[c]=[r[2] for r in list(dict.fromkeys([*distinct.values(),*ranks]))[:args.keep]]
        print('catalog',c,len(ranks),len(choices[c]),flush=True)
        if time.monotonic()-start>args.seconds:
            break
    pairs=list(dict.fromkeys(pair for p in panels for pair in combinations(sorted(p),2)))
    pairs=[pair for pair in pairs if all(c in choices for c in pair)]
    rng.shuffle(pairs)
    for a,b in pairs:
        for x,y in product(choices[a],choices[b]):
            if time.monotonic()-start>args.seconds:
                break
            if x[0]==initial[a][0] and y[0]==initial[b][0]:
                continue
            state=list(initial)
            state[a],state[b]=x,y
            score(tuple(state),False)
            if best<anchor_score:
                break
        else:
            print('pair done',a,b,len(seen),flush=True)
            continue
        break
    print('done',len(seen),dict(results),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--anchor',type=Path,default=W/'control.ir')
    p.add_argument('--panels',default='1,2,5,6,9,10;0,4,8,12;13,14,15')
    p.add_argument('--prefix',default='catalog')
    p.add_argument('--seconds',type=int,default=95)
    p.add_argument('--keep',type=int,default=16)
    run(p.parse_args())
