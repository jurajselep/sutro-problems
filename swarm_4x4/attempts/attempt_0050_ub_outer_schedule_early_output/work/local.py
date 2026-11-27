"""Coupled late-window trace mutations with exact tier recoloring."""
import sys,random,heapq,time
from collections import defaultdict
from pathlib import Path
from joint import ea,W

def ordered(prefix,ops,priority,outs):
    waiting=defaultdict(list)
    need={}
    ready=[]
    for v,op in ops.items():
        n=0
        for src in op.srcs:
            if src in ops:
                waiting[src].append(v)
                n+=1
        need[v]=n
        if not n: heapq.heappush(ready,(priority[v],v))
    tail=[]
    while ready:
        _,v=heapq.heappop(ready)
        tail.append(ops[v])
        for dst in waiting[v]:
            need[dst]-=1
            if not need[dst]:
                heapq.heappush(ready,(priority[dst],dst))
    if len(tail)!=len(ops): return None
    return ea.canonicalize_ssa(ea.SSAProgram(prefix+tail,tuple(outs)))

class Window:
    def __init__(self,seed,cut):
        self.pg=ea.parse_ir_to_ssa(seed)[0]
        self.prefix=self.pg.ops[:cut]
        self.ops={o.dest:o for o in self.pg.ops[cut:]}
        self.sem=ea.decompile_semantics(self.pg)
        self.groups=defaultdict(list)
        self.copies=[]
        self.muls=[]
        for v,op in self.ops.items():
            if op.code=='add':
                self.groups[self.sem[v][1]].append(v)
            elif op.code=='copy':
                self.copies.append(v)
            else:
                self.muls.append(v)
        self.atoms={}
        for c,adds in self.groups.items():
            self.atoms[c]=sorted({s for v in adds for s in self.ops[v].srcs if s not in adds})
        self.targets=[c for c,adds in self.groups.items() if len(adds)>1]

    def change(self,rng):
        ops=self.ops.copy()
        priority={i:i+rng.random()/100 for i in ops}
        n=max(ops)+1
        if len(self.targets)>1:
            cands=list(self.targets)
            if rng.random()<.7 and 10 in cands:
                cands.remove(10); cands.insert(0,10)
            for c in (cands[:1]+rng.sample(cands[1:],rng.randrange(1,min(3,len(cands)-1)+1))) if rng.random()<.7 else rng.sample(cands,2):
                ids=self.groups[c]
                avail=self.atoms[c].copy()
                for v in ids:
                    a,b=rng.sample(avail,2)
                    avail.remove(a); avail.remove(b); avail.append(v)
                    ops[v]=ea.SSAOp('add',v,(a,b))
                    base=max(a,b)+0.1
                    priority[v]=rng.choice([v,base,base+rng.randint(1,6)])
        # Shift multiple final products and staging operations as a single trial.
        p=rng.randint(1,4)
        for v in rng.sample(self.muls,min(len(self.muls),p)):
            priority[v]+=rng.choice((-1,1))*rng.randint(1,9)
        for v in rng.sample(self.copies,rng.randint(0,min(len(self.copies),2))):
            priority[v]+=rng.choice((-1,1))*rng.randint(1,8)
        mode=rng.randrange(6)
        if mode==0 and self.copies:
            v=rng.choice(self.copies)
            old=ops[v].srcs[0]
            for o in list(ops.values()):
                if v in o.srcs:
                    ops[o.dest]=ea.SSAOp(o.code,o.dest,tuple(old if s==v else s for s in o.srcs))
            del ops[v]
        if mode in (1,2):
            eligible=defaultdict(list)
            for v in self.muls:
                for s in ops[v].srcs: eligible[s].append(v)
            eligible=[(v,rs) for v,rs in eligible.items() if len(rs)>1]
            if eligible:
                v,rs=rng.choice(eligible)
                rs=rng.sample(rs,rng.randint(2,len(rs)))
                ops[n]=ea.SSAOp('copy',n,(v,))
                priority[n]=min(priority[x] for x in rs)-.01
                for r in rs:
                    o=ops[r]
                    ops[r]=ea.SSAOp(o.code,r,tuple(n if s==v else s for s in o.srcs))
        return ordered(self.prefix,ops,priority,self.pg.outputs)

def main(label,cut,seconds,seeds):
    rng=random.Random(5550+cut)
    space=[Window(Path(p).read_text(),cut) for p in seeds]
    best=10**4
    seen=set()
    trials=0
    stamp=time.monotonic()
    while time.monotonic()-stamp < seconds:
        if (W/'improved.ir').exists(): break
        pg=rng.choice(space).change(rng)
        if pg is None: continue
        key=hash((tuple(pg.ops),pg.outputs))
        if key in seen: continue
        seen.add(key)
        trials+=1
        ass,cost,exact=ea.solve_tier_exact(pg,max_tier=7,time_limit=.15,cutoff=min(669,best+1))
        if ass:
            ir=ea.emit_ir_from_ssa(pg,ass)
            assert ea.verify_and_score_ir(ir)==cost
            if cost<best:
                best=cost
                print('best',trials,best,exact,flush=True)
                (W/f'{label}_best.ir').write_text(ir)
            if cost<667:
                (W/'improved.ir').write_text(ir)
                break
            if cost==667 and len(space)<30:
                space.append(Window(ir,cut))
        if trials%250==0:
            print('trials',trials,'best',best,flush=True)
    print('completed',trials,'best',best,flush=True)

if __name__=='__main__':
    label,cut,seconds,*seeds=sys.argv[1:]
    main(label,int(cut),int(seconds),seeds)
