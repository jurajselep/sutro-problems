"""Rebuild capture trees at a mid-panel seam with coupled exact tier capacity."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import argparse
import random
import sys
import time

from adjoint416 import WORK, parse_ir_to_ssa, verify_and_score_ir
from signatures import signatures
sys.path.insert(1,str(next(WORK.parent.parent.glob("attempt_0228*/work"))))
from joint_routes import Trace, make_pattern, optimize, SSAOp, ALL_15_TREES


def graph(owner, pattern):
    # Leaves are indexed by this direction's chronological use.
    nodes = {owner: []}
    for _, op in pattern.ops:
        nodes[op.dest] = []
    for idx, (_, src) in enumerate(pattern.routes):
        nodes[src].append((0,idx))
    for _, op in reversed(pattern.ops):
        nodes[op.srcs[0]].append((1,tuple(sorted(nodes[op.dest]))))
    return tuple(sorted(nodes[owner]))


class Aperture(Trace):
    def __init__(self, text, forced, control):
        super().__init__(text)
        self.forced = forced
        self.control = control

    def input_patterns(self, owner, shift):
        fixed = self.baseline[owner]
        old = graph(owner,self.control.baseline[owner])
        if owner not in self.forced or graph(owner,fixed)!=old:
            yield fixed
        reads = [t for _,t in self.uses[owner]]
        uid = 1100+8*owner
        existing = {t for t,_ in self.fixed[owner]}
        ticks = {t-100+owner for t in reads}
        # Include after-copy, before-product, and previous-product cut choices.
        ticks.update(t-1024+90+owner for t in reads)
        ticks.update(t+80+owner for t in existing)
        ticks.update(existing)
        ticks = sorted(t for t in ticks if 0<t<reads[-1])
        for count in (0,1,2):
            for dates in combinations(ticks,count):
                variants = [tuple([owner] + [uid+i for i,t in enumerate(dates) if t<r])
                            for r in reads]
                for parents in ([(owner,)*count,(owner,uid)] if count==2 else [(owner,)*count]):
                    ops = tuple((t,SSAOp("copy",uid+i,(parents[i],))) for i,t in enumerate(dates))
                    for route in product(*variants):
                        used = set(route)|set(parents)
                        if not {owner,*range(uid,uid+count)} <= used:
                            continue
                        pat = make_pattern(ops,((owner,0),),tuple(zip(route,reads)),
                                           tuple(zip(reads,route)))
                        if owner not in self.forced or graph(owner,pat)!=old:
                            yield pat

    def output_patterns(self, owner, shift):
        yield self.baseline[owner]
        yield from super().output_patterns(owner,shift)
        out = owner-32
        # For each binary tree, let one node wait across up to two product boundaries.
        leaves = self.mul[out]
        nearby = [t for t,_ in self.math if leaves[1][1]<=t<=leaves[-1][1]+2048]
        for tree in ALL_15_TREES:
            for node in range(3):
                for later in nearby:
                    times = [t for _,t in leaves]
                    vals = [v for v,_ in leaves]
                    ops = []
                    for idx,(a,b) in enumerate(tree):
                        ready = max(times[a],times[b])
                        tick = max(ready, later if idx==node else 0) + 210+3*out+idx
                        if tick>=self.exit:
                            break
                        dest = 3100+8*out+idx
                        ops.append((tick,SSAOp("add",dest,(vals[a],vals[b]))))
                        vals.append(dest)
                        times.append(tick)
                    if len(ops)==3:
                        yield make_pattern(ops,leaves,((vals[-1],self.exit),), output=vals[-1])


def main():
    p=argparse.ArgumentParser()
    p.add_argument('input',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--seconds',type=int,default=120)
    args=p.parse_args()
    rng=random.Random(416)
    start=time.monotonic()
    control=Trace((WORK/"control.ir").read_text())
    old_word,_,old_routes=signatures(control.program)
    text=args.input.read_text()
    best=verify_and_score_ir(text)
    mid = (24, 25, 26, 27, 2, 6, 10, 14)
    centers = (24,25,26,27,28,31,16,19)
    focus = (32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47)
    stats=Counter()
    for idx in range(1000):
        if time.monotonic()-start >= args.seconds:
            break
        anchor=centers[idx%len(centers)]
        forced={anchor}
        source = Trace(text)
        if idx%3==0:
            # Permit the current changed copy tree to disappear only if another changes.
            forced={24} if idx%2==0 else {anchor}
        trace=Aperture(text,forced,control)
        owner_near = sorted(set(mid)|{anchor, 28, 29, 30,31, 16, 17, 18, 19})
        slots=[t for _,t in trace.uses[anchor]]
        outputs=sorted(focus,key=lambda o:min(abs(t-u) for _,t in trace.mul[o-32] for u in slots))
        extra = rng.sample(owner_near,1+idx%3)
        changes=forced|{anchor,*extra,*rng.sample(outputs[:8],1+idx%2)}
        target=best-1
        status,bound,ir=optimize(trace,changes,target,1.5,True,prune=True)
        stats[status]+=1
        print("trial",idx,status,round(bound,6),sorted(changes),sorted(forced),flush=True)
        if ir:
            pg,_=parse_ir_to_ssa(ir)
            word, _, routes = signatures(pg)
            if word==old_word or routes==old_routes:
                stats["filtered"]+=1
                print("filtered",verify_and_score_ir(ir),flush=True)
                continue
            text=ir
            best=verify_and_score_ir(text)
            args.output.with_suffix(".tmp").write_text(text)
            args.output.with_suffix(".tmp").replace(args.output)
            print("best",best,flush=True)
    print("DONE",best,dict(stats),flush=True)


if __name__=="__main__":
    main()
