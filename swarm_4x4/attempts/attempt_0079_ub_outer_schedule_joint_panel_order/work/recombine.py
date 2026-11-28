"""Replace an interior stage interval and exactly reallocate the composed trace."""
from collections import Counter
from itertools import product
from pathlib import Path
import random
import sys
import warnings
from dual import ea
from local_lib import order_ops
from splice_lib import load, splice

W=Path(__file__).resolve().parent

def signature(p):
    return tuple((o.code,*sorted(o.srcs)) for o in p.ops),p.outputs

def event_hint(trace):
    return {k:v for k,v in trace.cuts.items() if v[-1]>=40 and v[0]<=127}

def optimize(pg):
    live=order_ops(pg.ops,{o.dest:i for i,o in enumerate(pg.ops)},pg.outputs)
    return ea.canonicalize_ssa(ea.SSAProgram(live,pg.outputs))

def run(max_checks):
    warnings.filterwarnings('ignore',message='Unrecognized options')
    rng=random.Random(7979)
    references=[W/'frozen.ir',W/'packets220.ir',W/'masks1.ir']
    found=[]
    for line in (W/'polish.log').read_text().splitlines():
        p=line.split()
        if len(p)==4 and p[2]=='665' and p[3]=='optimal':
            found.append(Path(p[0]))
    all_paths=[p for p in references if p.exists()]+sorted(W.glob('tie220_*.ir'))+found
    visited=set()
    all_traces=[]
    for path in all_paths:
        t=load(path)
        sig=signature(t.p)
        if sig not in visited:
            visited.add(sig)
            all_traces.append(t)
    rng.shuffle(all_traces)
    seen=set(visited)
    pairs=list(product(all_traces[:32],all_traces))
    rng.shuffle(pairs)
    hb={id(t):event_hint(t) for t in all_traces}
    cnt=Counter()
    def trial(pg,tag):
        pg=optimize(pg)
        key=signature(pg)
        if key in seen:return False
        seen.add(key)
        a,c,finished=ea.solve_tier_exact(pg,max_tier=8,cutoff=666,time_limit=.30)
        cnt[c]+=1
        if a and c<=665 and (cnt[c]==1 or c<665):
            ir=ea.emit_ir_from_ssa(pg,a)
            assert ea.verify_and_score_ir(ir)==c
            (W/f'recombined_{c}.ir').write_text(ir)
            print('BEST',c,finished,tag,flush=True)
        if sum(cnt.values())%250==0:print('PROGRESS',sum(cnt.values()),min(cnt),cnt[665],flush=True)
        return c<665 and a or sum(cnt.values())>=max_checks
    for a,b in pairs:
        if a is b:continue
        ha,he=hb[id(a)],hb[id(b)]
        common=list(ha.keys() & he.keys())
        local=[(k,l) for k,l in product(common,repeat=2) if 3<l.bit_count()-k.bit_count()<15 and k&l==k]
        rng.shuffle(local)
        for k,l in local[:9]:
            ca,cb=rng.choice(ha[k]),rng.choice(he[k])
            middle=splice(a,b,ca,cb,True)
            if middle is None:continue
            sem=ea.decompile_semantics(middle)
            # Load the temporary first junction as a semantic trace for a
            # second junction that restores the outer seed's suffix.
            p=W/'splice_stage.ir'
            stage=splice_lib_trace(middle,sem,p)
            for cc,cd in product(stage.cuts.get(l,[]),ha[l]):
                pg=splice(stage,a,cc,cd,True)
                if pg is None:continue
                if trial(pg,(a.path.name,ca,b.path.name,cb,cc,cd)):
                    print('FINAL',len(all_traces),sum(cnt.values()),dict(cnt),flush=True)
                    return
    print('FINAL',len(all_traces),sum(cnt.values()),dict(cnt),flush=True)

def splice_lib_trace(p, sem, path):
    from splice_lib import Trace
    ids={v:(sem[v],0) for v in range(32)}
    counts=Counter()
    _,b,e,_,_,_=ea.extract_liveness_and_cliques(p)
    bits=0
    cuts={0:[0]}
    for i,o in enumerate(p.ops,1):
        t=sem[o.dest]
        ids[o.dest]=(t,0)
        if o.code=='copy':
            counts[t]+=1
            ids[o.dest]=(t,counts[t])
        if o.code=='mul':
            bits|=1<<(4*t[1]+t[2].bit_length()-1)
        cuts.setdefault(bits,[]).append(i)
    return Trace(path,p,ids,sem,(b,e),cuts)

if __name__=='__main__':
    run(int(sys.argv[1]))
