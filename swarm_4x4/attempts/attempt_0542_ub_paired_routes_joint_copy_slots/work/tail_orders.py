"""Enumerate every topological suffix after the B[3,0] capture."""
import argparse
import ast
from probe import *

def linear_orders(ops):
    if not ops:
        yield []
        return
    pending={o.dest for o in ops}
    for index,op in enumerate(ops):
        if pending.intersection(op.srcs):
            continue
        for rest in linear_orders(ops[:index]+ops[index+1:]):
            yield [op,*rest]

def run(a):
    recipe=ast.literal_eval((WORK/'tie.recipe').read_text())
    q,_=ea.parse_ir_to_ssa((WORK/'tie.ir').read_text())
    seed,_=ea.parse_ir_to_ssa(Path(recipe['seed']).read_text())
    moves={i:v for i,(v,_,_) in enumerate(recipe['schedule'],32)}
    moves.update({v:v for v in range(32)})
    x=next(v for v in moves if moves[v]==recipe['pair'][0])
    comp=next(v for v in moves if moves[v]==recipe['hits'][0][0])
    b0,e0=lives(seed.ops,seed.outputs)
    span=max(e0[v]-b0[v] for v in recipe['pair'])
    rents=Rents(q)
    stats=Counter()
    stop=time.monotonic()+a.seconds
    prefix=q.ops[:132]
    assert prefix[-1].code=='copy' and graph(q)[0][prefix[-1].dest]==28
    for i,tail in enumerate(linear_orders(q.ops[len(prefix):])):
        if i < a.skip or (i-a.skip) % a.shards != a.shard:
            continue
        if time.monotonic()>stop:
            stats['time limit']+=1
            break
        seq=prefix+tail
        birth,end=lives(seq,q.outputs)
        if end[x]-birth[x]>=span:
            stats['not shorter']+=1
            continue
        p=valid(seq,q.outputs)
        dual=rents.lower(p,seq,(comp,),1)
        if dual>a.cap*SCALE:
            stats['dual cutoff']+=1
            continue
        layout,score,exact=allocate(p,eligible=(comp,),cutoff=a.cap+1,max_tier=8,time_limit=.6)
        if layout is None:
            stats['solver cutoff' if score<10**9 else 'undecided']+=1
            continue
        stats[(score,exact)]+=1
        out=ea.emit_ir_from_ssa(p,layout)
        assert ea.verify_and_score_ir(out)==score
        save={**recipe,'shrink':span-(end[x]-birth[x]),'score':score,'exact':exact,
              'schedule':[(moves[o.dest],o.code,tuple(moves[v] for v in o.srcs)) for o in seq]}
        (WORK/(a.label+'.ir')).write_text(out)
        (WORK/(a.label+'.recipe')).write_text(repr(save)+'\n')
        print('witness',score,[o.dest for o in tail],flush=True)
        a.cap=score-1
    print('finish',dict(stats),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('label')
    p.add_argument('--seconds',type=int,default=80)
    p.add_argument('--cap',type=int,default=664)
    p.add_argument('--skip',type=int,default=0)
    p.add_argument('--shards',type=int,default=1)
    p.add_argument('--shard',type=int,default=0)
    run(p.parse_args())
