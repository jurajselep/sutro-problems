"""Walk exact-scored plateaus using alternating two- and three-output panels."""
import argparse
from collections import Counter
import random

from panel import WORK, Panel, ea, signature


def key(pg):
    return tuple((op.code, tuple(sorted(op.srcs)) if op.code=='add' else op.srcs)
                 for op in pg.ops), pg.outputs


def span(pg):
    _,birth,death,_,_,_ = ea.extract_liveness_and_cliques(pg)
    return sum(b-a for a,b in zip(birth,death))


def run(args):
    rng = random.Random(args.seed)
    anchors = [(WORK/f).read_text() for f in args.anchors]
    starts = [ea.parse_ir_to_ssa(raw)[0] for raw in anchors]
    frontier = [(ea.verify_and_score_ir(raw), span(pg), pg) for raw,pg in zip(anchors,starts)]
    best = min(item[:2] for item in frontier)
    seen = {key(pg) for pg in starts}
    counts = Counter()
    for trial in range(args.steps):
        if trial % 17 == 0:
            _,_,pg = frontier[(trial//17)%len(starts)]
        else:
            _,_,pg = rng.choice(frontier)
        c = rng.randrange(16)
        nearby = [v for v in range(16) if v != c and (v//4 == c//4 or v%4 == c%4)]
        partners = nearby if rng.random() < .8 else [v for v in range(16) if v!=c]
        outputs = tuple(sorted([c,*rng.sample(partners,1+(trial%4==0))]))
        panel = Panel(pg,outputs)
        slots = panel.slots.copy()
        radius = 3 if rng.random()<.85 else 9
        for i in rng.sample(range(len(slots)),rng.choice((1,1,1,2,2,3))):
            slots[i] = min(len(panel.fixed),max(0,slots[i]+rng.randint(-radius,radius)))
        slots.sort()
        old = {c:signature(panel.original,c) for c in outputs}
        weights = {c:rng.randint(2,5) for c in outputs}
        route = []
        for pressure,path in panel.paths(slots,weights):
            if all(signature(path,c)==old[c] for c in outputs):
                continue
            moves = sum(c!=d for (c,_,_),(d,_,_) in zip(path,panel.original))
            route.append((pressure+rng.uniform(-16,16)-moves*2,path))
        for _,path in sorted(route)[:2]:
            proposal = panel.build(slots,path)
            k = key(proposal)
            if k in seen:
                continue
            seen.add(k)
            limit = 667 if trial%5==0 else 666
            assign,cost,exact = ea.solve_tier_exact(proposal,max_tier=8,cutoff=limit,time_limit=.55)
            counts['placed' if assign else 'screened',cost,exact] += 1
            if not assign:
                continue
            info = cost,span(proposal)
            if info < best or (info == best and not (WORK/args.output).exists()):
                best = info
                ir = ea.emit_ir_from_ssa(proposal,assign)
                assert ea.verify_and_score_ir(ir) == cost
                (WORK/args.output).write_text(ir)
                print('best',trial,outputs,info,'slots',slots,'path',path,flush=True)
            frontier.append((*info,proposal))
            if len(frontier) > 40:
                # Keep the starts and retain diversity on equal-score plateaus.
                worst = max(item[0] for item in frontier[len(starts):])
                doomed = [i for i,item in enumerate(frontier)
                          if i>=len(starts) and item[0]==worst]
                del frontier[rng.choice(doomed)]
        if trial%100==99:
            print('step',trial+1,'seen',len(seen),'counts',dict(counts),flush=True)
    print('final',len(seen),dict(counts),flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--steps',type=int,default=900)
    parser.add_argument('--seed',type=int,default=395)
    parser.add_argument('--anchors',nargs='+',default=['control.ir','pilot.ir','broad.ir'])
    parser.add_argument('--output',default='walk.ir')
    run(parser.parse_args())
