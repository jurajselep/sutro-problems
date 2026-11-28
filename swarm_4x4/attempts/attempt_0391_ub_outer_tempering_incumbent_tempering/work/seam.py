"""Joint template moves on a shared capture seam of a scored plateau state."""
import argparse
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import random
import sys
import time

from refine import records, score_4x4
swarm = Path(__file__).resolve().parents[3]
sys.path.insert(1, str(next((swarm/'attempts').glob('attempt_0228*/work'))))
from joint_routes import Trace, make_pattern, optimize
from exact_alloc import SSAOp, ALL_15_TREES, parse_ir_to_ssa

class Seam(Trace):
    def __init__(self, ir, center):
        super().__init__(ir)
        self.center = center

    def input_patterns(self, owner, shift):
        yield self.baseline[owner]
        readers = tuple(t for _, t in self.uses[owner])
        captures = tuple(t for t, _ in self.fixed[owner])
        untouched = [(t, op) for t, op in self.fixed[owner] if abs(t-self.center) > 4096]
        if len(untouched) > 1:
            return
        slots = {t for t in captures if abs(t-self.center) <= 4096}
        for d in (-2,-1,0,1,2):
            cut=self.center+1024*d+160+owner
            if 0 < cut < readers[-1]:
                slots.add(cut)
        slots.update(t-64+owner for t in readers if abs(t-self.center) <= 4096)
        slots = sorted({*slots, *(t for t,_ in untouched)})
        retained = {t for t,_ in untouched}
        uid = 4000+8*owner
        for n in range(0, min(2,len(slots))+1):
            for times in combinations(slots,n):
                if not retained.issubset(times):
                    continue
                live_choices = [(owner,*[uid+i for i,t in enumerate(times) if t < read])
                                for read in readers]
                for copy_parents in ([(owner,) * n, (owner, uid)] if n == 2 else [(owner,) * n]):
                    for route in product(*live_choices):
                        if any(v not in route and v not in copy_parents for v in range(uid,uid+n)):
                            continue
                        ops=tuple((t,SSAOp('copy',uid+i,(src,))) for i,(t,src) in enumerate(zip(times,copy_parents)))
                        yield make_pattern(ops,((owner,0),),tuple(zip(route,readers)),tuple(zip(readers,route)))

    def output_patterns(self, owner, shift):
        yield self.baseline[owner]
        cell = owner-32
        leaves = self.mul[cell]
        base_times = [t for t,_ in self.baseline[owner].ops]
        for tree in ALL_15_TREES:
            for offset in (-1024,0,1024):
                ticks=[t for _,t in leaves]
                vals=[v for v,_ in leaves]
                ops=[]
                for i,(a,b) in enumerate(tree):
                    earliest=max(ticks[a],ticks[b])
                    proposed=base_times[min(i,len(base_times)-1)]
                    if abs(proposed-self.center)<=4096:
                        proposed+=offset
                    tick=max(earliest,proposed)+224+3*cell+i
                    if tick>=self.exit:
                        break
                    dest=5000+8*cell+i
                    ops.append((tick,SSAOp('add',dest,(vals[a],vals[b]))))
                    ticks.append(tick)
                    vals.append(dest)
                if len(ops)==3:
                    yield make_pattern(ops,leaves,[(vals[-1],self.exit)],output=vals[-1])

def candidates(ir):
    trace = Trace(ir)
    _, colors = parse_ir_to_ssa(ir)
    for capture in range(32):
        for center, op in trace.fixed[capture]:
            if colors[op.dest] > 4:
                continue
            input_peers = [o for o in range(32) if o != capture and any(
                abs(t-center)<=3072 for _,t in trace.uses[o])]
            reductions = [o for o in range(32,48) if any(
                abs(t-center)<=3072 for t,_ in trace.fixed[o])]
            if input_peers and reductions:
                yield center,capture,input_peers,reductions

def main():
    p=argparse.ArgumentParser()
    p.add_argument('archive',type=Path)
    p.add_argument('prefix',type=Path)
    p.add_argument('--seconds',type=float,default=90)
    p.add_argument('--seed',type=int,default=391)
    p.add_argument('--tail', action='store_true')
    args=p.parse_args()
    rng=random.Random(args.seed)
    end=time.monotonic()+args.seconds
    sample=[]
    for line, ir in records(args.archive):
        state,vertex,score=map(int,line.split())
        if score!=665 or state==0:
            continue
        if len(sample)<60:
            sample.append((state,ir))
        else:
            rank=rng.randrange(1,state+1)
            if rank<len(sample):
                sample[rank]=(state,ir)
    seen=set()
    counts=Counter()
    for trial in range(2000):
        if time.monotonic()>end:
            break
        state,ir=rng.choice(sample)
        assert score_4x4(ir)==665
        options=list(candidates(ir))
        if args.tail:
            options=[item for item in options if item[1] in {28,29,30,31}]
        if not options:
            continue
        cut,owner,peers,cells=rng.choice(options)
        group={owner,rng.choice(peers),rng.choice(cells)}
        if args.tail:
            group.add(rng.choice([28,29,30,31]))
        if trial % 3 == 1:
            group.add(rng.choice(cells))
        if trial % 3 == 2:
            group.add(rng.choice(peers))
        key=state,cut,tuple(sorted(group))
        if key in seen:
            continue
        seen.add(key)
        outcome,lb,child=optimize(Seam(ir,cut),group,664,2,True,prune=True)
        counts[outcome]+=1
        print(state,cut,sorted(group),outcome,lb,flush=True)
        if child is not None:
            score=score_4x4(child)
            assert score<=664
            args.prefix.with_suffix('.best.ir').write_text(child)
            args.prefix.with_suffix('.exit.json').write_text(json.dumps({
                'parent':state,'cut':cut,'owners':sorted(group),'score':score,
                'archive':str(args.archive)},indent=2))
            print('EXIT',score,key,flush=True)
            break
    print('DONE',dict(counts),flush=True)
if __name__=='__main__':
    main()
