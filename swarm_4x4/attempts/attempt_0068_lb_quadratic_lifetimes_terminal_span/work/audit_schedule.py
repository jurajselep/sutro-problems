"""Audit witnesses against the exact backwards quadratic liveness semantics."""
from matmul import score_4x4
from matmul import matmul as mm

def rank(q):
    rows = [0] * 32
    for u,v in q:
        rows[u] ^= 1<<v
        rows[v] ^= 1<<u
    pivots={}
    for row in rows:
        while row:
            pivot=row.bit_length()-1
            if pivot in pivots:
                row ^= pivots[pivot]
            else:
                pivots[pivot]=row
                break
    return len(pivots)

def inspect(ir):
    inputs,ops,outputs=mm._parse(ir)
    mem={a:({u},set(),0) for u,a in enumerate(inputs)}
    history=[]
    reads=[]
    writes={}
    for step,(op,(dst,*srcs)) in enumerate(ops,1):
        args=[mem[a] for a in srcs]
        reads.extend((step,op,a,birth,rank(q)) for a,(_,q,birth) in zip(srcs,args)
                     if a>4 and q)
        if op=="mul":
            (la,qa,_),(lb,qb,_)=args
            assert not qa and not qb
            form=set()
            for u in la:
                for v in lb:
                    if u!=v:
                        form.symmetric_difference_update({tuple(sorted((u,v)))})
            value=(set(),form,step)
        elif op=="copy":
            lin,form,_=args[0]
            value=(lin,form,step)
        else:
            (la,qa,_),(lb,qb,_)=args
            value=(la^lb,qa^qb,step)
        mem[dst]=value
        writes[dst]=step
        history.append((op,dst,list(zip(srcs,args)),value))
    live=set(outputs)
    products=0
    for op,dst,srcs,(_,q,_) in reversed(history):
        if dst not in live:
            continue
        live.remove(dst)
        if op=="mul":
            products+=bool(q)
        elif q:
            live.update(a for a,(_,q,_) in srcs if q)
    cut=sorted(writes[a] for a in outputs)[6]
    assert not live and products == 58 and len(reads)==1
    step,op,addr,birth,dim=reads[0]
    last_cheap_mul = max(i for i,(op,(dst,*_)) in enumerate(ops,1) if op=="mul" and dst<=4)
    assert birth < cut < step and op=="add"
    assert birth < last_cheap_mul < step
    assert (sum(a>4 for a in outputs),dim) in ((12,6),(13,2))
    return score_4x4(ir),sum(a>4 for a in outputs),products,cut,last_cheap_mul,reads
