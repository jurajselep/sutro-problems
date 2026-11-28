"""Schedule both k-halves of a Strassen tile with four quadratic cells."""
from functools import lru_cache
from pathlib import Path

from matmul import score_4x4

USES = (
    ((0,1),(3,1)), ((2,1),(3,-1)), ((1,1),(3,1)), ((0,1),(2,1)),
    ((0,-1),(1,1)), ((3,1),), ((0,1),),
)
FORMS = (
    ((1,4),(1,4)), ((3,4),(1,)), ((1,),(2,-4)), ((4,),(3,-1)),
    ((1,2),(4,)), ((3,-1),(1,2)), ((2,-4),(3,4)),
)

def tile_order():
    usage = USES * 2
    masks = [sum(1<<i for i, users in enumerate(usage) if any(o==out for o,_ in users))
             for out in range(4)]
    full=(1<<len(usage))-1

    @lru_cache(None)
    def solve(done):
        if done==full:
            return 0, ()
        active={o for o,m in enumerate(masks) if done&m and done&m!=m}
        best=(100,())
        for i, users in enumerate(usage):
            if done>>i&1:
                continue
            next_done=done|1<<i
            complete={o for o,_ in users if next_done&masks[o]==masks[o]}
            new={o for o,_ in users if not done&masks[o]}
            if len(active-complete)+len(new)>4:
                continue
            spend=len(users) if len(active)==4 else 0
            if spend and new:
                continue
            score, tail=solve(next_done)
            best=min(best,(spend+score,(i,*tail)))
        return best
    return solve(0)

def build(carry_rank):
    inputs=list(range(5,37))
    outputs=list(range(41,57))
    for index, address in ((0,1),(1,2),(4,3),(5,4)):
        if carry_rank == 6 or index != 5:
            outputs[index] = address
    ops=[]
    def emit(op,d,*s):
        ops.append((op,(d,*s)))
    def a(i,k):
        return inputs[4*i+k]
    def b(k,j):
        return inputs[16+4*k+j]

    spill,order=tile_order()
    assert spill==0, (spill,order)
    parked=57
    if carry_rank == 2:
        emit("mul",parked,a(0,0),b(0,0))
    if carry_rank == 6:
        emit("mul",1,a(0,0),b(0,0))
        emit("mul",2,a(0,1),b(1,0))
        emit("add",1,1,2)
        emit("mul",2,a(0,2),b(2,0))
        emit("add",parked,1,2)

    def tile(i,j):
        usage=USES*2
        pending=[sum(any(o==out for o,_ in users) for users in usage) for out in range(4)]
        active={}
        signs={}
        def linear(tags,src,dst):
            vals=[src[abs(t)-1] for t in tags]
            if len(vals)==1:
                return vals[0]
            emit("add" if tags[1]>0 else "sub",dst,*vals)
            return dst
        for product in order:
            half=product//7
            ai=[a(i+di,2*half+k) for di in range(2) for k in range(2)]
            bi=[b(2*half+k,j+dj) for k in range(2) for dj in range(2)]
            left,right=FORMS[product%7]
            tmp=min(set(range(1,5))-set(active.values()))
            emit("mul",tmp,linear(left,ai,58),linear(right,bi,59))
            # Existing accumulators consume the product before it becomes a new one.
            existing=[(o,s) for o,s in usage[product] if o in active]
            new=[(o,s) for o,s in usage[product] if o not in active]
            for out,sign in existing:
                pending[out]-=1
                slot=active[out]
                if pending[out]:
                    emit("add" if sign==signs[out] else "sub",slot,slot,tmp)
                else:
                    dst=outputs[4*(i+out//2)+j+out%2]
                    if signs[out]==1:
                        emit("add" if sign==1 else "sub",dst,slot,tmp)
                    else:
                        assert sign==1
                        emit("sub",dst,tmp,slot)
                    del active[out]
            for out,sign in new[:-1]:
                dst=min(set(range(1,5))-set(active.values())-{tmp})
                emit("copy",dst,tmp)
                active[out]=dst
                signs[out]=sign
                pending[out]-=1
            for out,sign in new[-1:]:
                active[out]=tmp
                signs[out]=sign
                pending[out]-=1
        assert not active and not any(pending)

    for i,j in ((0,2),(2,0),(2,2)):
        tile(i,j)
    def finish(i,j,ks,acc,tmp,dst):
        emit("mul",acc,a(i,ks[0]),b(ks[0],j))
        for k in ks[1:]:
            emit("mul",tmp,a(i,k),b(k,j))
            emit("add",dst if k==ks[-1] else acc,acc,tmp)
    for i,j,tmp in ((0,1,2),(1,0,3),(1,1,4)):
        finish(i,j,[0,1,2,3],1,tmp,outputs[4*i+j])
    if carry_rank == 2:
        finish(0,0,[1,2,3],1,4,1)
    else:
        emit("mul",1,a(0,3),b(3,0))
    emit("add",1,1,parked)
    return "\n".join([",".join(map(str,inputs)),
        *(f"{op} {','.join(map(str,args))}" for op,args in ops),
        ",".join(map(str,outputs))])+"\n"

if __name__=="__main__":
    print(tile_order())
    for rank in (2,6):
        ir=build(rank)
        print(rank,score_4x4(ir))
        Path(__file__).with_name(f"carry_rank{rank}.ir").write_text(ir)
