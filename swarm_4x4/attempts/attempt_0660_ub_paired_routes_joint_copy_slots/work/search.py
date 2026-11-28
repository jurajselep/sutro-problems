"""Bound-guided relocations of hybrid block operations on stable exterior traces."""
import argparse
from collections import Counter
from hashlib import sha256
from heapq import heappush, heappop
from math import exp
from random import Random
from probe import *
from winograd import _parse

def load_ir(path):
    ins,trace,exits=_parse(path.read_text())
    memory={a:i for i,a in enumerate(ins)}
    linear=[True]*32
    encoded=[False]*32
    ops=[]
    for i,(op,(dst,*src)) in enumerate(trace,32):
        if op!='copy' and len(src)==1:src.insert(0,dst)
        operands=tuple(memory[a] for a in src)
        is_linear=op!='mul' and all(linear[v] for v in operands)
        linear.append(is_linear)
        encoded.append((is_linear and op!='copy') or any(encoded[v] for v in operands))
        ops.append((op,operands))
        memory[dst]=i
    block=set()
    for v in reversed(range(32,len(linear))):
        op,src=ops[v-32]
        # Winograd ancestors include its two products of unencoded operands.
        if v in block or (encoded[v] and (linear[v] or op in ('mul','sub') or
            all((u in block or encoded[u] or ops[u-32][0]=='mul') for u in src))):
            if all(u>=32 for u in src) or linear[v] or op=='mul':
                block.add(v)
                if not linear[v]:block.update(u for u in src if u>=32 and ops[u-32][0]!='copy')
    # The inferred set can include downstream joins. Moving these holds the
    # exterior instruction order fixed outside the quadratic fanout.
    out=[memory[a] for a in exits]
    return ops,[*ins,*[0 if v in block else 1 for v in range(32,len(linear))]],out

def corridor(data):
    ops,hints,out=data
    root=list(range(32))
    for op,src in ops:
        root.append(root[src[0]] if op=='copy' else None)
    input_uses=[(v,u) for v,(_,src) in enumerate(ops,32) if not hints[v]
                for u in src if root[u] is not None]
    block_roots={root[u] for _,u in input_uses}
    lo=min(v for v,_ in input_uses)-8
    hi=max(v for v,_ in input_uses)+8
    extended=list(hints)
    for v,(op,src) in enumerate(ops,32):
        if not hints[v]:continue
        if op=='copy' and root[v] in block_roots:
            extended[v]=0
        elif lo<=v<=hi and op=='mul' and any(root[u] in block_roots for u in src):
            extended[v]=0
        elif op in ('add','sub') and any(u>=32 and not hints[u] for u in src):
            extended[v]=0
    return ops,extended,out

def bake(data,order):
    ops,hints,out=data
    new_id={v:i for i,v in enumerate([*range(32),*order])}
    return ([(ops[v-32][0],tuple(new_id[u] for u in ops[v-32][1])) for v in order],
            [*hints[:32],*[hints[v] for v in order]],[new_id[v] for v in out])

def fingerprint(data):
    ops,_,out=data
    op_id={'copy':0,'mul':1,'add':2,'sub':3}
    digest=sha256(bytes(z for op,src in ops for z in (op_id[op],*src)))
    digest.update(bytes(out))
    return digest.digest()

def run_seed(data,rng,steps,estimate,cache,on_candidate,baseline):
    ops,hints,out=data
    initial=tuple(range(32,len(hints)))
    movable=[v for v in initial if hints[v]==0]
    users=[[] for v in hints]
    for v,(_,src) in enumerate(ops,32):
        for x in src:users[x].append(v)
    for x in out:users[x].append(len(hints))
    order=initial
    current=estimate(lives(data))
    best=(current,initial)
    on_candidate(current,data)
    stats=Counter()
    for step in range(steps):
        if step%750==0:
            order=best[1] if step%2250 else initial
            current=best[0] if step%2250 else estimate(lives(data))
        v=rng.choice(movable)
        pos={x:i for i,x in enumerate(order)}
        place=pos[v]
        src=ops[v-32][1]
        early=max((pos.get(x,-1)+1 for x in src),default=0)
        late=min((pos.get(x,len(order)) for x in users[v]),default=len(order))-1
        if early==late:
            stats['pinned']+=1
            continue
        targets=[early,late,max(early,place-1),min(late,place+1),rng.randint(early,late)]
        for x in src:
            before=[pos[y] for y in users[x] if pos.get(y,len(order))<place]
            if before:targets.append(max(early,max(before)+1))
        dest=rng.choice(targets)
        if dest==place:
            stats['no_move']+=1
            continue
        reduced=order[:place]+order[place+1:]
        new_order=reduced[:dest]+(v,)+reduced[dest:]
        trial=bake(data,new_order)
        key=fingerprint(trial)
        if key in cache:
            stats['cache_hit']+=1
            floor=cache[key]
        else:
            floor=estimate(lives(trial))
            cache[key]=floor
            stats['unique']+=1
            if floor>=baseline:stats['pruned']+=1
            else:on_candidate(floor,trial)
        if floor<best[0]:best=(floor,new_order)
        temp=0.5+2.5*(1-(step%750)/750)
        if floor<=current or rng.random()<exp((current-floor)/temp):
            order,current=new_order,floor
            stats['accepted']+=1
    return stats,best[0]

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--seeds',nargs='*',default=[])
    ap.add_argument('--steps',type=int,default=3500)
    ap.add_argument('--limit',type=int,default=16)
    ap.add_argument('--pool',type=int,default=36)
    ap.add_argument('--corridor',action='store_true')
    ap.add_argument('--label',default='search')
    ap.add_argument('--baseline',type=int,default=730)
    ap.add_argument('--random-seed',type=int,default=660)
    args=ap.parse_args()
    start=perf_counter()
    seeds=[]
    for path in map(Path,args.seeds):
        if path.suffix=='.ir':seeds.append(load_ir(path))
        else:seeds.extend(json.loads(path.read_text()))
    estimate=packing()
    rng=Random(args.random_seed)
    cache={}
    retained=set()
    heap=[]
    seq=0
    def propose(floor,data):
        nonlocal seq
        if floor>=args.baseline or len(heap)==args.pool and -heap[0][0]<floor:return
        key=fingerprint(data)
        if key in retained:return
        retained.add(key)
        seq+=1
        heappush(heap,(-floor,-seq,key,data))
        if len(heap)>args.pool:
            _,_,k,_=heappop(heap)
            retained.remove(k)
    if args.corridor:seeds=[corridor(data) for data in seeds]
    setup=perf_counter()-start
    start=perf_counter()
    total=Counter()
    for i,seed in enumerate(seeds[:args.limit],1):
        stats,floor=run_seed(seed,rng,args.steps,estimate,cache,propose,args.baseline)
        total.update(stats)
        print(dict(seed=i,best_floor=floor,**stats),flush=True)
    screen=perf_counter()-start
    print(dict(setup_seconds=setup,screen_seconds=screen,unique_per_second=total['unique']/screen,**total),flush=True)
    start=perf_counter()
    winner=args.baseline
    symbolic=0
    checks=0
    selected=sorted(heap,reverse=True)
    (w/(args.label+'-seeds.json')).write_text(json.dumps([data for _,_,_,data in selected]))
    for neg,_,_,data in selected:
        floor=-neg
        if floor>=winner:break
        greedy,hint=allocate(data,1)
        score,addr=exact(data,hint)
        assert floor<=score
        ir=render(data,addr)
        t=perf_counter()
        assert score==score_4x4(ir)
        symbolic+=perf_counter()-t
        checks+=1
        print(dict(floor=floor,greedy=greedy,exact=score),flush=True)
        if score<winner:
            winner=score
            (w/(args.label+'.ir')).write_text(ir)
    print(dict(best=winner,full_checks=checks,full_seconds=perf_counter()-start,symbolic_seconds=symbolic),flush=True)

if __name__=='__main__':
    main()
