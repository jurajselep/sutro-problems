"""Screen three-stage capture trees against the 664 target on adjoint ties."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import argparse
import random
import time

from adjoint416 import WORK
from joint416 import Aperture, Trace, optimize, make_pattern, SSAOp
from signatures import signatures
from exact_alloc import parse_ir_to_ssa, verify_and_score_ir


class Depth(Aperture):
    def __init__(self, text, key, control):
        super().__init__(text,{key},control)
        self.key=key

    def input_patterns(self, owner, shift):
        yield from super().input_patterns(owner,shift)
        if owner != self.key:
            return
        reads=tuple(t for _,t in self.uses[owner])
        slots=sorted({t-900+owner for t in reads}|{t-64+owner for t in reads})
        slots=[t for t in slots if 0<t<reads[-1]]
        values=(owner,*(2100+8*owner+i for i in range(3)))
        for dates in combinations(slots,3):
            # Every later capture may use any earlier replica. A live child
            # can consume a stage even when that stage serves no product.
            routes=[tuple([owner]+[values[i+1] for i,t in enumerate(dates) if t<r])
                    for r in reads]
            for parents in product(*[values[:i+1] for i in range(3)]):
                ops=tuple((t,SSAOp("copy",values[i+1],(parents[i],)))
                          for i,t in enumerate(dates))
                for route in product(*routes):
                    if not set(values)<=set(route)|set(parents):
                        continue
                    yield make_pattern(ops,((owner,0),),tuple(zip(route,reads)),
                                       tuple(zip(reads,route)))


def roots():
    for path in (WORK/"joint.ir",*sorted(WORK.glob("cycle-*.ir"))):
        if path.exists():
            yield path.read_text()
    for path in sorted(WORK.glob("cycle-*.pool")):
        for part in path.read_text().split("END\n"):
            if not part or "\n" not in part:
                continue
            label, text=part.split("\n",1)
            if label.startswith("665|"):
                yield text


def main():
    args=argparse.ArgumentParser()
    args.add_argument("--seconds",type=int,default=120)
    opts=args.parse_args()
    rng=random.Random(41604)
    control=Trace((WORK/"control.ir").read_text())
    sig_old=signatures(control.program)
    choices={}
    for text in roots():
        if verify_and_score_ir(text)!=665:
            continue
        sig=signatures(parse_ir_to_ssa(text)[0])
        if sig[0]!=sig_old[0] and sig[2]!=sig_old[2]:
            choices.setdefault(sig,text)
    pool=list(choices.values())
    print("distinct roots",len(pool),flush=True)
    stats=Counter()
    end=time.monotonic()+opts.seconds
    for n in range(1000):
        if time.monotonic()>=end:
            break
        text=pool[n%len(pool)]
        key=(31,24,25,19,27,28,30,16)[n%8]
        trace=Depth(text,key,control)
        slots=[t for _,t in trace.uses[key]]
        def proximity(refs):
            return min(abs(s-u) for s in slots for _,u in refs)
        owners=sorted(set(range(32))-{key},key=lambda o:proximity(trace.uses[o]))
        cells=sorted(range(16),key=lambda o:proximity(trace.mul[o]))
        changes={key,*rng.sample(owners[:10],2),*[32+c for c in rng.sample(cells[:7],2)]}
        status,bound,ir=optimize(trace,changes,664,2.0,True,prune=True)
        stats[status]+=1
        print("trial",n,status,round(bound,6),key,sorted(changes),flush=True)
        if ir:
            sig=signatures(parse_ir_to_ssa(ir)[0])
            if sig[0]!=sig_old[0] and sig[2]!=sig_old[2]:
                print("best",verify_and_score_ir(ir),flush=True)
                (WORK/"depth.ir").write_text(ir)
                break
            stats["filtered"]+=1
    print("DONE",dict(stats),flush=True)


if __name__=="__main__":
    main()
