"""Search conditioned whole-group source assignment at the fused tile seam."""
from collections import defaultdict
import argparse
from packet377 import *

def groups(prog,tile,rng):
    _,_,hot,aliases=model(prog,tile)
    owners=defaultdict(list)
    for v,u in aliases.items():
        owners[u].append(v)
    forms=set()
    for p in prog.ops:
        if p.dest in hot and p.code=='mul':
            stack=list(p.srcs)
            while stack:
                s=stack.pop()
                if s in aliases:
                    forms.add(aliases[s])
                else:
                    stack.extend(prog.ops[s-32].srcs)
    options=[]
    for u in sorted(forms):
        for v in owners[u]:
            if v<32:
                continue
            readers=[p.dest for p in prog.ops if p.code!='copy' and p.dest>v
                     and any(aliases.get(s)==u for s in p.srcs)]
            for first in range(len(readers)):
                for last in range(first+1,len(readers)+1):
                    destinations=set(readers[first:last])
                    options.append((u,v,destinations))
            # Bypass a copy for its complete group. DCE drops the resulting dead copy.
            actual={p.dest for p in prog.ops if v in p.srcs}
            if actual:
                options.append((u,u,actual))
    rng.shuffle(options)
    for i in range(len(options)*2):
        pair=[options[i%len(options)]]
        if i>=len(options):
            other=rng.choice(options)
            if other[0]!=pair[0][0]:
                pair.append(other)
        seq=list(prog.ops)
        for u,v,destinations in pair:
            for d in sorted(destinations):
                o=seq[d-32]
                seq[d-32]=SSAOp(o.code,d,tuple(v if aliases.get(x)==u else x for x in o.srcs))
        if seq!=prog.ops:
            yield canonicalize_ssa(SSAProgram(seq,prog.outputs))

def main(args):
    src=Path(args.source).read_text()
    best=verify_and_score_ir(src)
    lead,_=parse_ir_to_ssa(src)
    out=Path(args.output)
    out.write_text(src)
    rng=random.Random(args.seed)
    seen=set()
    begin=time.monotonic()
    frontier=[lead]
    while frontier and time.monotonic()-begin<args.seconds:
        p=frontier.pop(0)
        for q in groups(p,tiles[args.tile],rng):
            if time.monotonic()-begin>=args.seconds:
                break
            key=tuple(q.ops)
            if key in seen:
                continue
            seen.add(key)
            ir,cost,exact=measure(q,cutoff=best+1,limit=.32)
            if ir and cost<best:
                best=cost
                out.write_text(ir)
                print('best',best,'traces',len(seen),'exact',exact,flush=True)
                frontier=[q]
                break
            if ir and len(frontier)<5:
                frontier.append(q)
    print('done',best,'traces',len(seen),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('tile',type=int)
    a.add_argument('source')
    a.add_argument('output')
    a.add_argument('--seed',type=int,default=377)
    a.add_argument('--seconds',type=float,default=85)
    main(a.parse_args())
