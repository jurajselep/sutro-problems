"""Screen shorter-lifetime Winograd schedules with integer interval bounds."""
from winograd import *
import argparse
from heapq import nsmallest, heappop, heappush
from random import Random

def lives(data):
    ops,_,out=data
    last=[-1]*(32+len(ops))
    reads=[0]*len(last)
    for i,(_,src) in enumerate(ops):
        for v in src:
            last[v]=i
            reads[v]+=1
    for v in out:
        last[v]=len(ops)
        reads[v]+=1
    return [(max(0,v-31),last[v],reads[v]) for v in range(len(last))]

def bound(intervals):
    # Each disjoint group of values shares a cut within the group.
    # At such a cut match the largest weights to the least expensive cells.
    n=max(b for a,b,r in intervals)
    born=[[] for _ in range(n+1)]
    dies=[0]*(n+1)
    for v,(a,b,r) in enumerate(intervals):
        assert r and a<=b
        born[a].append(v)
        dies[b] |= 1<<v
    live=0
    cliques=[]
    wgt=[r for a,b,r in intervals]
    for new,dead in zip(born,dies):
        for v in new:live|=1<<v
        if dead:cliques.append(live)
        live^=dead
    allv=(1<<len(intervals))-1
    weights=sorted(range(len(wgt)),key=lambda v:-wgt[v])
    tiers=[isqrt(i) for i in range(len(wgt))]
    by_weight=[(1<<v,wgt[v]) for v in weights]
    best=0
    for ordering in (cliques,cliques[::-1],sorted(cliques,key=int.bit_count,reverse=True)):
        rem=allv
        extra=0
        for c in ordering:
            c &= rem
            rem ^= c
            if c.bit_count()<=1:continue
            i=0
            for bit,r in by_weight:
                if c&bit:
                    extra+=r*tiers[i]
                    i+=1
        best=max(best,extra)
    return sum(wgt)+best

def packing():
    from ctypes import CDLL, POINTER, c_int
    f=CDLL(str(w/'packing.so')).prefix_bound
    f.argtypes=[c_int,c_int,POINTER(c_int)]
    f.restype=c_int
    def run(intervals):
        arr=(c_int*(3*len(intervals)))(*(x for iv in intervals for x in iv))
        return f(max(b for _,b,_ in intervals),len(intervals),arr)
    return run

def retime(data, policy):
    ops,hints,out=data
    # Stable schedule of incumbent instructions. Slide newly built linear
    # forms toward the most recent exterior use of the same physical values.
    order=list(range(32,len(hints)))
    users=[[] for _ in hints]
    for v,(_,src) in enumerate(ops,32):
        for u in src:users[u].append(v)
    for v in out:users[v].append(len(hints))
    linear=[True]*32
    for op,src in ops:
        linear.append(op!='mul' and all(linear[u] for u in src))
    for v,(op,src) in enumerate(ops,32):
        if hints[v] or not linear[v]:
            continue
        # Only linear forms may move. An input-root or retained COPY is linear,
        # and linear Winograd forms depend exclusively on other linear forms.
        pos={x:i for i,x in enumerate(order)}
        end=pos[v]
        earliest=max((pos.get(u,-1)+1 for u in src),default=0)
        shared=[pos[z]+1 for u in src for z in users[u]
                if z in pos and hints[z] and pos[z]<end]
        capture=max(earliest,max(shared,default=earliest))
        target=(capture if policy=='shared' else earliest)
        if target<end:
            order.pop(end)
            order.insert(target,v)
    perm={v:i for i,v in enumerate([*range(32),*order])}
    return ([(ops[v-32][0],tuple(perm[u] for u in ops[v-32][1])) for v in order],
            [*hints[:32],*[hints[v] for v in order]],[perm[v] for v in out])

def exact(data,hint):
    from ortools.sat.python import cp_model
    ops,_,out=data
    iv=lives(data)
    model=cp_model.CpModel()
    tiers=range(1,9)
    x=[{t:model.new_bool_var('') for t in tiers} for _ in iv]
    for v in range(len(iv)):
        model.add_exactly_one(x[v].values())
        for t in tiers:model.add_hint(x[v][t],int(t==isqrt(hint[v]-1)+1))
    cuts={tuple(v for v,(a,b,r) in enumerate(iv) if a<=g<=b) for g in range(len(ops)+1)}
    maximal=[]
    for cut in sorted(cuts,key=len,reverse=True):
        s=set(cut)
        if not any(s<=larger for larger in maximal):
            maximal.append(s)
            for t in tiers:model.add(sum(x[v][t] for v in cut)<=2*t-1)
    model.minimize(sum(r*t*x[v][t] for v,(_,_,r) in enumerate(iv) for t in tiers))
    solver=cp_model.CpSolver()
    solver.parameters.num_workers=1
    solver.parameters.max_time_in_seconds=10
    status=solver.solve(model)
    assert status==cp_model.OPTIMAL,solver.status_name(status)
    slots=[]
    for t in tiers:
        slots.append([(0,z) for z in range((t-1)**2+1,t*t+1)])
    addr=[None]*len(iv)
    for v,(a,b,r) in enumerate(iv):
        t=next(t for t in tiers if solver.value(x[v][t]))
        free,z=min(slots[t-1])
        assert free<=a
        slots[t-1].remove((free,z))
        slots[t-1].append((b+1,z))
        addr[v]=z
    return int(solver.objective_value),addr

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--limit',type=int,default=216)
    parser.add_argument('--mode',choices=['pilot','packed','retimed','early'],default='pilot')
    parser.add_argument('--cycle',type=int,choices=(0,1,2),default=0)
    parser.add_argument('--transpose',action='store_true')
    parser.add_argument('--shortlist',type=int,default=12)
    args=parser.parse_args()
    t=perf_counter()
    estimate=bound if args.mode=='pilot' else packing()
    pairs=list(combinations(range(4),2))
    blocks=list(product(pairs,repeat=3))
    Random(660).shuffle(blocks)
    seen=set()
    floors=[]
    pool=[]
    pruned=0
    for R,K,C in blocks[:args.limit]:
        for orient in (0,1,2,3):
            r=R[::-1] if orient&1 else R
            c=C[::-1] if orient&2 else C
            for mask in (0,15) if args.mode=='pilot' else range(16):
                data=construct(r,K,c,mask,args.transpose,args.cycle)
                if args.mode in ('retimed','early'):
                    data=retime(data,'shared' if args.mode=='retimed' else 'early')
                ops,hints,out=data
                key=tuple(ops),tuple(out)
                if key in seen:continue
                seen.add(key)
                floor=estimate(lives(data))
                floors.append(floor)
                if floor>=664:pruned+=1
                # Keep a small diagnostic shortlist even when the incumbent cannot be beaten.
                if len(pool)==args.shortlist and floor>pool[-1][0]:continue
                score,addr=allocate(data,1)
                pool.append((floor,score,len(seen),data,addr))
                pool.sort(key=lambda x:x[:3])
                del pool[args.shortlist:]
    screen=perf_counter()-t
    print(dict(unique=len(seen),seconds=screen,per_second=len(seen)/screen,pruned=pruned,
               floor_min=min(floors),floor_max=max(floors)),flush=True)
    stem=args.mode+('-transpose' if args.transpose else '')+(f'-cycle{args.cycle}' if args.cycle else '')
    (w/(stem+'-seeds.json')).write_text(json.dumps([x[3] for x in pool]))
    winner=10**6
    t=perf_counter()
    checks=0
    symbolic=0
    for floor,greedy,_,data,addr in pool:
        score,addr=exact(data,addr)
        assert floor<=score
        ir=render(data,addr)
        ts=perf_counter()
        assert score_4x4(ir)==score
        symbolic+=perf_counter()-ts
        checks+=1
        print(floor,greedy,score,flush=True)
        if score<winner:
            winner=score
            (w/(stem+'.ir')).write_text(ir)
    print(dict(best=winner,full_checks=checks,full_seconds=perf_counter()-t,symbolic_seconds=symbolic),flush=True)

if __name__=='__main__':main()
