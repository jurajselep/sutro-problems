import replicate as z
from replicate import w
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import json,sys,time
sys.path.insert(0,str(next(w.parents[1].glob('attempt_0641*/work'))))
from exact_batch import check
def render(order):
    place={v:i for i,v in enumerate(order)};tiers={};copy_at={};queue=[];rd={};original=list(z.events)
    for v in range(z.M):
        uses=[place[z.events[t][1]] if t in z.events else len(order) for t,k,j in z.uses[v]]
        for (t,k,j),i in zip(z.uses[v],uses):rd[i,k]=(v,j)
        needed=[len(order)]*(len(z.copies[v])+1)
        for (t,k,j),i in zip(z.uses[v],uses):needed[j]=min(needed[j],i)
        for j in range(len(z.copies[v]),0,-1):
            t,parent=z.copies[v][j-1]
            before=min(needed[j],sum(a<t for a in original))
            needed[parent]=min(needed[parent],before);queue.append((before,t,v,j,parent))
    ops=[]
    for i in range(len(order)+1):
        for _,t,v,j,parent in sorted(row for row in queue if row[0]==i):ops.append(('copy',(v,j),[(v,parent)]))
        if i<len(order):
            t=z.births[order[i]];op,dst,ab=z.events[t];ops.append((op,(dst,0),[rd[i,k] for k in range(len(ab))]))
    last={};birth={(v,0):0 for v in range(32)};reads={}
    for i,(op,dst,ab) in enumerate(ops,1):
        birth[dst]=i
        for u in ab:last[u]=i;reads[u]=reads.get(u,0)+1
    out=[rd[len(order),k] for k in range(16)]
    for v in out:last[v]=len(ops)+1;reads[v]=reads.get(v,0)+1
    cells=[0]*80;addr={}
    for v in sorted(birth,key=lambda u:(-reads[u],birth[u])):
        a=birth[v];e=last[v];bits=((1<<(e-a))-1)<<a
        j=next(j for j in range(1,80) if not cells[j]&bits);cells[j]|=bits;addr[v]=j
    csv=lambda l:','.join(map(str,l))
    return '\n'.join([csv(addr[v,0] for v in range(32)),*[op+' '+csv([addr[dst],*[addr[x] for x in ab]]) for op,dst,ab in ops],csv(addr[x] for x in out)])+'\n'
def go(item):
    i,(bound,order)=item
    ir=render(order);assert z.score_4x4(ir)>=bound;seed=w/f'guided-{i}.ir';seed.write_text(ir)
    r,out=check(seed);assert out is not None and r['score']>=bound
    if r['score']<664:(w/f'guided-win-{i}.ir').write_text(out)
    return dict(lower=bound,**r)
start=time.perf_counter();cases=json.loads((w/'order-shortlist.json').read_text())
with ThreadPoolExecutor(4) as ex:rows=list(ex.map(go,enumerate(cases)))
(w/'guided.json').write_text(json.dumps({'rows':rows,'seconds':time.perf_counter()-start})+'\n')
print(min(row['score'] for row in rows),len(rows))
