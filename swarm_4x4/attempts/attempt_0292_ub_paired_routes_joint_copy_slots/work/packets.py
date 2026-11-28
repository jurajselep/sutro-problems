"""Beam search over matched producer/consumer packet slides at both copy endpoints."""
import argparse
from collections import Counter
from pathlib import Path
import random
import sys
import time

WORK=Path(__file__).resolve().parent
sys.path.insert(0,str(next(WORK.parents[1].glob('attempt_0119*/work'))))
from coalesce import ea, graph, pairs, valid
from force_slot import allocator

def packet_after(node, nodes, uses):
    block = [node]
    while len(block)<4:
        readers = {u for u,_ in uses[block[-1]] if u in nodes}
        if len(readers)!=1:
            break
        follower, = readers
        if follower-block[-1] > 12:
            break
        block.append(follower)
    return tuple(block)

def shift(order, packet, anchor, after=False):
    fixed = [v for v in order if v not in packet]
    idx = fixed.index(anchor)+after
    return tuple(fixed[:idx] + list(packet) + fixed[idx:])

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('path')
    ap.add_argument('roots',type=int,nargs='+')
    ap.add_argument('--seconds',type=float,default=85)
    ap.add_argument('--label',default='packet')
    ap.add_argument('--cutoff',type=int,default=669)
    ap.add_argument('--limit',type=int,default=60000)
    ap.add_argument('--insert',action='store_true')
    args=ap.parse_args()
    rng=random.Random(292)
    allocate=allocator(ea)
    begin=time.monotonic()
    original=Path(args.path).read_text()
    assert ea.verify_and_score_ir(original)==665
    base,oldloc = ea.parse_ir_to_ssa(original)
    roots, olduses = graph(base)
    _, oldbirth, oldend, *_ = ea.extract_liveness_and_cliques(base)
    rawnodes={op.dest:op for op in base.ops}
    best=(args.cutoff,0,0)
    stats=Counter()
    bestorders={}
    configurations=[]
    for a,b in pairs(base):
        if roots[a] not in args.roots or oldloc[a]!=1:
            continue
        nodes={k:v for k,v in rawnodes.items() if k not in (a,b)}
        readers=tuple(sorted({v for v,_ in olduses[a]+olduses[b]} - {a,b}))
        if not all(v in nodes for v in readers):
            continue
        wing={v for v in nodes if abs(a-v)<=9 or abs(readers[-1]-v)<=9}
        pred=max(v for v in nodes if nodes[v].code!='copy' and v<a)
        arith=next(v for v in nodes if nodes[v].code!='copy' and v>a)
        duration=max(oldend[a]-oldbirth[a],oldend[b]-oldbirth[b])
        menu=[]
        for reader in readers[:1]+readers[-1:]:
            chain=packet_after(reader,nodes,olduses)
            for width in range(1,len(chain)+1):
                pack=chain[:width]
                for anchor in nodes:
                    if abs(anchor-reader)<16 and anchor not in pack:
                        menu.append((pack,anchor))
        configurations.append((a,b,nodes,readers,wing,pred,arith,duration,menu))
        bestorders[a]={tuple(nodes):(args.cutoff+1,0,0)}
    seen=set()
    for k in range(args.limit):
        if not configurations or time.monotonic()-begin>args.seconds:
            break
        a,b,nodes,readers,wing,pred,arith,duration,menu=configurations[k%len(configurations)]
        serial=k//len(configurations)
        if serial<len(menu):
            order=shift(tuple(nodes),*menu[serial])
        else:
            order=rng.choice(list(bestorders[a]))
            for _ in range(rng.choice([1,1,2,2,3])):
                v=rng.choice(sorted(wing))
                chain=packet_after(v,nodes,olduses)
                pack=chain[:rng.randint(1,len(chain))]
                anchor=rng.choice([w for w in order if abs(v-w)<=15 and w not in pack])
                order=shift(order,pack,anchor,rng.choice((True,False)))
        rewritten={v:ea.SSAOp(nodes[v].code,v,tuple(a if s==b else s for s in nodes[v].srcs))
                   for v in order}
        first=min(order.index(v) for v in readers)
        trace=list(rewritten.values())
        trace.insert(first,ea.SSAOp('copy',a,(roots[a],)))
        idx={op.dest:j for j,op in enumerate(trace)}
        if idx[readers[-1]]-first>=duration and all(idx[v]-first>=duration for v in readers[-1:]):
            stats['long'] += 1
            continue
        variants=[(trace,None)]
        start=idx[pred]+1
        finish=next((j for j in range(start,len(trace)) if trace[j].code!='copy'),start)
        if args.insert and serial>=len(menu) and start<=finish:
            potential=sorted({s for op in trace[finish:finish+7] for s in op.srcs
                              if s not in (a,b) and roots[s]!=roots[a] and idx.get(s,-1)<start})
            if potential:
                source=rng.choice(potential)
                users=[op.dest for op in trace[start:start+12] if source in op.srcs]
                if users:
                    dest=max(rawnodes)+1
                    for count in {1,len(users)}:
                        targeted=set(users[:count])
                        trial=[ea.SSAOp(op.code,op.dest,tuple(dest if s==source else s for s in op.srcs))
                               if op.dest in targeted else op for op in trace]
                        trial.insert(start,ea.SSAOp('copy',dest,(source,)))
                        variants.append((trial,dest))
        for ops,inserted in variants:
            p=valid(ops,base.outputs)
            if p is None or len(p.ops)!=len(ops):
                stats['dependency']+=1
                continue
            mapping={op.dest:i for i,op in enumerate(ops,32)}|{v:v for v in range(32)}
            _,birth,end,*_ = ea.extract_liveness_and_cliques(p)
            merged=mapping[a]
            short=duration-(end[merged]-birth[merged])
            if short<=0:
                stats['long']+=1
                continue
            pre=mapping[pred]-31
            next_arith=next(j for j in range(pre,len(ops)) if ops[j].code!='copy')+1
            cuts=tuple(range(pre,next_arith))
            eligible={i for v,i in mapping.items() if v>=32 and roots.get(v)!=roots[a]
                      and any(birth[i]<=cut<end[i] for cut in cuts)
                      and not(oldloc.get(v)==1 and oldbirth[v]<=oldbirth[pred]<oldend[v])}
            key=(a,tuple(p.ops),tuple(sorted(eligible)))
            if key in seen:
                stats['duplicate']+=1
                continue
            seen.add(key)
            if not eligible:
                stats['no occupant']+=1
                continue
            loc,score,exact=allocate(p,eligible=eligible,cutoff=max(667,best[0]+1),
                                     max_tier=8,time_limit=0.5)
            stats['allocated' if loc else 'cutoff']+=1
            if loc is None:
                continue
            selected=[(v,i,birth[i],end[i]) for v,i in mapping.items() if i in eligible and loc[i]==1]
            assert selected
            if score>best[0]+1:
                continue
            rank=(score,-int(inserted in [v for v,*_ in selected]),-short)
            pool=bestorders[a]
            # Keep two-step starting points even when their first transfer costs 666 or 667.
            if rank<pool.get(order,(1000,0,0)):
                pool[order]=rank
                if len(pool)>24:
                    del pool[max(pool,key=pool.get)]
            if rank<best:
                best=rank
                ir=ea.emit_ir_from_ssa(p,loc)
                assert ea.verify_and_score_ir(ir)==score
                detail={'pair':(a,b,roots[a]),'predecessor':pred,'old':[(oldloc[v],oldbirth[v],oldend[v])
                        for v in (a,b)],'cuts':cuts,'new':(merged,loc[merged],birth[merged],end[merged]),
                        'occupants':selected,'inserted':inserted,'order':order,'exact':exact,'score':score}
                (WORK/f'{args.label}.ir').write_text(ir)
                (WORK/f'{args.label}.txt').write_text(repr(detail))
                print('witness',rank,detail,flush=True)
            if score<=665:
                stats['exchange',score]+=1
        if k % 4000 == 3999:
            print('progress',k,round(time.monotonic()-begin,1),dict(stats),flush=True)
    print('finish',k,round(time.monotonic()-begin,1),dict(stats),flush=True)

if __name__=='__main__':
    main()
