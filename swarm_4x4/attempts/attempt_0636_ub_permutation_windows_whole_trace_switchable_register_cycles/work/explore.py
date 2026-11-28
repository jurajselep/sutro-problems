"""Score materialized address rotations independently, including every boundary repair."""
import json,math,random,subprocess,sys,time
from pathlib import Path
w=Path(__file__).resolve().parent
sys.path.insert(0,str(w.parents[3]))
from matmul import _parse,score_4x4
def prepare(ir):
    inp,ops,out=_parse(ir)
    ops=[(op,([args[0],args[0],args[1]] if len(args)==2 and op!='copy' else args)) for op,args in ops]
    n=len(ops);d=max(inp+out+[x for op,args in ops for x in args])
    reads=[[0]*(d+1) for _ in range(n+1)];live=[set() for _ in range(n+1)]
    live[n]=set(out)
    for a in out:reads[n][a]+=1
    for t in reversed(range(n)):
        op,(dest,*src)=ops[t]
        live[t]=(live[t+1]-{dest})|set(src)
        for a in src:reads[t][a]+=1
    stream=f'{n} {d}\n'+''.join(str(sum(1<<a for a in ls))+' '+' '.join(map(str,r[1:]))+'\n' for ls,r in zip(live,reads))
    return inp,ops,out,live,stream

def bridge(c,mapping,active):
    edges={x:mapping[x] for x in c if x in active}
    moves=[]
    if len(edges)==len(c):
        temp=next(i for i in range(1,64) if i not in active and i not in c)
        src=c[0];dest=edges.pop(src);moves.append(('copy',[temp,src]))
        edges[temp]=dest
    while edges:
        src,dest=next((a,b) for a,b in edges.items() if b not in edges)
        moves.append(('copy',[dest,src]));del edges[src]
    return moves

def render(data,l,r,c):
    inp,ops,out,live,_=data;forward=dict(zip(c,c[1:]+c[:1]));inv={v:k for k,v in forward.items()}
    ren=lambda a:forward.get(a,a)
    before=bridge(c,forward,live[l]) if l else []
    after=bridge(c,inv,set(map(ren,live[r]))) if r<len(ops) else []
    precise=ops[:l]+before+[(op,list(map(ren,args))) for op,args in ops[l:r]]+after+ops[r:]
    csv=lambda arr:','.join(map(str,arr))
    return '\n'.join([csv(inp if l else map(ren,inp)),*[op+' '+csv(args) for op,args in precise],csv(out if r<len(ops) else map(ren,out))])+'\n'
def probe(ir,seed):
    data=prepare(ir);before=score_4x4(ir);start=time.perf_counter();proc=subprocess.run([w/'windows'],input=data[-1],capture_output=True,text=True,check=True)
    (w/f'kernel-{seed}.txt').write_text(proc.stderr)
    rows=[tuple(map(int,s.split())) for s in proc.stdout.splitlines()]
    floor=rows[0][0];rng=random.Random(seed)
    ranked=sorted(set(row[0] for row in rows))
    # Sample all tied minima and a reproducible spread of losing predictions.
    samples=[]
    for delta in ranked[:6]: 
        sector=[row for row in rows if row[0]==delta];samples.extend(rng.sample(sector,min(140,len(sector))))
    samples.extend(rng.sample(rows,60))
    verified={};start=time.perf_counter()
    for delta,l,r,*cycle in samples:
        cand=render(data,l,r,cycle)
        if cand not in verified:
            verified[cand]=score_4x4(cand);assert before+delta==verified[cand],(delta,l,r,cycle,verified[cand],before)
    elapsed=time.perf_counter()-start
    winners=[cand for cand,v in verified.items() if v==before+floor and cand!=ir]
    if winners:best=rng.choice(winners)
    else:best=ir
    return best,dict(start=before,best=before+floor,distinct_full_checks=len(verified),render_and_verify_seconds=elapsed,kernel=proc.stderr.strip())
if __name__=='__main__':
    root=(w.parent/'candidate/best_4x4.ir').read_text();best=root;current=root;seen={root};reports=[]
    for i in range(6):
        cand,record=probe(current,i+636);reports.append(record);print(record,flush=True)
        if score_4x4(cand)<score_4x4(best):best=cand
        if cand in seen:break
        seen.add(cand);current=cand
    (w/'winner.ir').write_text(best);(w/'neutral.ir').write_text(current);(w/'results.json').write_text(json.dumps(reports)+'\n')
