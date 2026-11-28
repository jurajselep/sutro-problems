"""Move one B[3,0] packet into a slot released after the A replica merge."""
from collections import Counter
import argparse
import time

from coalesce import HERE, ea, graph, valid, check


def recipes(p):
    roots, users = graph(p)
    sem = ea.decompile_semantics(p)
    copy = next(v for v in range(32,32+len(p.ops)) if roots[v]==28)
    captures = [v for v in roots if roots[v] in (7,11,15) and v>=32]
    baseline = list(p.ops)
    new_copy = 32+len(p.ops)
    for v,arg in users[copy]:
        row = sem[v][1]//4
        if row==0:
            continue
        packet = [o for o in baseline if o.dest >= v and sem[o.dest][:2]==sem[v][:2]]
        for take in range(1,len(packet)+1):
            bundle = packet[:take]
            skip={o.dest for o in bundle}
            for cursor in range(min(captures)-3,max(captures)+9):
                for src in range(3):
                    if src==2 and cursor<=max(s for s in bundle[0].srcs if s!=copy):
                        continue
                    for root_direct in (False,True):
                        # Choice 0 reads B's original directly. Choice 1 stages a
                        # second replica. Choice 2 advances the existing stage.
                        new_source = (28,new_copy,copy)[src]
                        head = bundle[0]
                        repl = tuple(new_source if i==arg else roots[s] if root_direct else s
                                     for i,s in enumerate(head.srcs))
                        if repl==head.srcs and src==0:
                            continue
                        ops=[]
                        for o in baseline:
                            if o.dest==cursor:
                                if src==1:
                                    ops.append(ea.SSAOp('copy',new_copy,(28,)))
                                elif src==2:
                                    ops.append(baseline[copy-32])
                                ops.append(ea.SSAOp(head.code,head.dest,repl))
                                ops.extend(bundle[1:])
                            if o.dest not in skip and (src!=2 or o.dest!=copy):
                                ops.append(o)
                        q=valid(ops,p.outputs)
                        if q:
                            yield (row,take,cursor,src,root_direct),q


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('names',nargs='+')
    ap.add_argument('--seconds',type=float,default=110)
    args=ap.parse_args()
    deadline=time.monotonic()+args.seconds
    seen=set()
    for name in args.names:
        p,_=ea.parse_ir_to_ssa((HERE/name).read_text())
        counts=Counter()
        for desc,q in recipes(p):
            if time.monotonic()>deadline:
                break
            k=tuple(q.ops),q.outputs
            if k in seen:
                counts['duplicate']+=1
                continue
            seen.add(k)
            score,ir,exact=check(q,666)
            counts['exact or cutoff',score,bool(ir),exact]+=1
            if ir:
                print('witness',name,desc,score,flush=True)
                if score<665:
                    (HERE/'advance_gain.ir').write_text(ir)
                    return
        print('summary',name,dict(counts),flush=True)
        if time.monotonic()>deadline:
            break


if __name__=='__main__':
    main()
