"""Price a partial-sum relocation together with transposed input captures."""
from collections import Counter
from pathlib import Path
import argparse
import random
import time

from adjoint416 import WORK, parse_ir_to_ssa, verify_and_score_ir
from depth416 import roots
from joint416 import Aperture, Trace, make_pattern, optimize, SSAOp
from signatures import signatures


class Partial(Aperture):
    def output_patterns(self, owner, shift):
        index=owner-32
        leaves=self.mul[index]
        for pattern in super().output_patterns(owner,shift):
            yield pattern
            birth={v:t for v,t in leaves}
            birth.update({op.dest:t for t,op in pattern.ops})
            # Copy the intermediate either immediately after formation or
            # at a product boundary that crosses its live interval.
            for read_tick,op in pattern.ops:
                for side,src in enumerate(op.srcs):
                    if src in {v for v,_ in leaves}:
                        continue
                    early=birth[src]+40+index
                    cuts={early,read_tick-48-index}
                    cuts.update(t+40+index for t,_ in self.math if birth[src]<t<read_tick)
                    for cut in sorted(cuts):
                        if not birth[src]<cut<read_tick:
                            continue
                        fresh=7000+index
                        sources=tuple(fresh if i==side else v for i,v in enumerate(op.srcs))
                        changed=tuple((t,SSAOp("add",o.dest,sources) if o.dest==op.dest else o)
                                      for t,o in pattern.ops)
                        copy=(cut,SSAOp("copy",fresh,(src,)))
                        edits=tuple(sorted((*changed,copy)))
                        yield make_pattern(edits,leaves,((pattern.output,self.exit),),
                                           output=pattern.output)


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--seconds",type=int,default=100)
    args=p.parse_args()
    control=Trace((WORK/"control.ir").read_text())
    old=signatures(control.program)
    rng=random.Random(41605)
    pool={}
    for text in roots():
        pg,_=parse_ir_to_ssa(text)
        sig=signatures(pg)
        if sig[0]!=old[0] and sig[2]!=old[2] and verify_and_score_ir(text)==665:
            pool.setdefault(sig,text)
    seeds=list(pool.values())
    stop=time.monotonic()+args.seconds
    stats=Counter()
    for i in range(500):
        if time.monotonic()>=stop:
            break
        text=seeds[i%len(seeds)]
        trace=Trace(text)
        now=signatures(trace.program)
        anchor=next(r for r,(a,b) in enumerate(zip(now[2],old[2])) if a!=b)
        trace=Partial(text,{anchor},control)
        slots=[u for _,u in trace.uses[anchor]]
        outputs=sorted(range(16),key=lambda o:min(abs(s-t) for s,_ in trace.fixed[32+o] for t in slots))
        owners=sorted(set(range(32))-{anchor},key=lambda o:min(abs(s-t) for _,s in trace.uses[o] for t in slots))
        changes={anchor,*rng.sample(owners[:8],1+i%2),*[32+c for c in rng.sample(outputs[:7],1+i%2)]}
        status,bound,ir=optimize(trace,changes,664,1.8,True,prune=True)
        stats[status]+=1
        print("trial",i,status,round(bound,6),sorted(changes),flush=True)
        if ir:
            sig=signatures(parse_ir_to_ssa(ir)[0])
            if sig[0]!=old[0] and sig[2]!=old[2]:
                print("best",verify_and_score_ir(ir),flush=True)
                (WORK/"partial.ir").write_text(ir)
                break
            stats["filtered"]+=1
    print("DONE",dict(stats),flush=True)


if __name__=="__main__":
    main()
