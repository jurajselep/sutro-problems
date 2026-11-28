"""Test whether retiming a competing tail capture pays for the chosen coalescence."""
import argparse
import ast
from probe import *

sys.path.insert(0,str(next(WORK.parents[1].glob('attempt_0419*/work'))))
from trees import schedules

def run(a):
    detail=ast.literal_eval((WORK/'tie.recipe').read_text())
    q,_=ea.parse_ir_to_ssa((WORK/'tie.ir').read_text())
    seed,_=ea.parse_ir_to_ssa(Path(detail['seed']).read_text())
    b0,e0=lives(seed.ops,seed.outputs)
    span=max(e0[v]-b0[v] for v in detail['pair'])
    labels={i:v for i,(v,_,_) in enumerate(detail['schedule'],32)}
    ids={v:i for i,v in labels.items()}
    ids.update({i:i for i in range(32)})
    labels.update({i:i for i in range(32)})
    donor=ids[detail['pair'][0]]
    comp=ids[detail['hits'][0][0]]
    roots,_=graph(q)
    capture=next(o for o in q.ops[::-1] if o.code=='copy' and roots[o.dest]==28)
    rents=Rents(seed)
    menu=[(c,raw,t,g) for c in (12,0,13,14,15)
          for raw,t,g in schedules(q,c)]
    random.Random(542).shuffle(menu)
    checked=set()
    stats=Counter()
    stop=time.monotonic()+a.seconds
    for c,raw,tree,gaps in menu:
        if time.monotonic()>stop:
            break
        index=raw.index(capture)
        for shift in (0,-1,1,-2,2,-3,3,-4,4):
            to=index+shift
            if not 0<=to<len(raw):
                continue
            seq=list(raw)
            seq.insert(to,seq.pop(index))
            key=tuple(seq)
            if key in checked:
                continue
            checked.add(key)
            birth,end=lives(seq,q.outputs)
            if any(birth[s]>=birth[o.dest] for o in seq for s in o.srcs):
                stats['dependency']+=1
                continue
            shrink=span-(end[donor]-birth[donor])
            if shrink<=0 or not birth[comp]<=98<end[comp]:
                stats['handoff or contraction']+=1
                continue
            p=valid(seq,q.outputs)
            target=comp if comp<32 else next(i for i,o in enumerate(seq,32) if o.dest==comp)
            original_ids=[ea.SSAOp(o.code,labels[o.dest],tuple(labels[s] for s in o.srcs)) for o in seq]
            lower=rents.lower(p,original_ids,(target,),1)
            if lower>a.cap*SCALE:
                stats['dual cutoff']+=1
                continue
            layout,score,exact=allocate(p,eligible=(target,),cutoff=a.cap+1,max_tier=8,time_limit=.75)
            if layout is None:
                stats['solver cutoff' if score<10**9 else 'undecided']+=1
                continue
            stats[(score,exact)]+=1
            ir=ea.emit_ir_from_ssa(p,layout)
            assert ea.verify_and_score_ir(ir)==score
            witness={**detail,'shrink':shrink,'score':score,'exact':exact,'schedule':[(o.dest,o.code,o.srcs) for o in original_ids]}
            (WORK/(a.label+'.ir')).write_text(ir)
            (WORK/(a.label+'.recipe')).write_text(repr(witness)+'\n')
            print('witness',c,tree,gaps,shift,score,flush=True)
            a.cap=min(a.cap,score-1)
    print('finish',len(checked),dict(stats),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('label')
    p.add_argument('--cap',type=int,default=664)
    p.add_argument('--seconds',type=int,default=105)
    run(p.parse_args())
