"""Cyclically rotate the three legs of Winograd's trace tensor.

Transpose each linear circuit by traversing its edges backward and accumulating
signed adjoints, preserving sharing instead of expanding linear forms.
"""
import argparse
from splice440 import *

class Graph:
    def __init__(self, start, reverse_order=False):
        self.start=start
        self.ops=[]
        self.reverse_order=reverse_order

    def put(self, code, a, b):
        v=self.start+len(self.ops)
        self.ops.append(SSAOp(code,v,(a,b)))
        return v

    def combine(self, x, y):
        a,s=x
        b,t=y
        if s==t:
            return self.put('add',a,b),s
        return (self.put('sub',a,b),1) if s>0 else (self.put('sub',b,a),1)

    def forward(self, formulas, inputs, outs):
        p=dict(enumerate(inputs))
        for o in formulas:
            a,b=(p[v] for v in o.srcs)
            p[o.dest]=self.combine(a,(b[0],-b[1] if o.code=='sub' else b[1]))
        return [p[v] for v in outs]

    def adjoint(self, formulas, input_adjoint, outs, count):
        pending=defaultdict(list)
        for v, signed in zip(outs,input_adjoint):
            pending[v].append(signed)
        def flush(v):
            terms=pending.pop(v)
            if self.reverse_order:
                terms.reverse()
            value=terms[0]
            for term in terms[1:]:
                value=self.combine(value,term)
            return value
        for o in reversed(formulas):
            node,sign=flush(o.dest)
            a,b=o.srcs
            pending[a].append((node,sign))
            pending[b].append((node,-sign if o.code=='sub' else sign))
        return [flush(v) for v in range(count)]

def standard(alternate):
    a,b,c,d=range(4)
    left=Graph(4)
    s1=left.put('add',c,d)
    s2=left.put('sub',s1,a)
    s3=left.put('sub',a,c)
    s4=left.put('sub',b,s2)
    e,f,g,h=range(4)
    right=Graph(4)
    t1=right.put('sub',f,e)
    t2=right.put('sub',h,t1)
    t3=right.put('sub',h,f)
    t4=right.put('sub',t2,g)
    m1,m2,m3,m4,m5,m6,m7=range(7)
    dec=Graph(7)
    x=dec.put('add',m1,m2)
    u2=dec.put('add',m1,m6)
    u3=dec.put('add',u2,m7)
    u4=dec.put('add',u2,m5)
    y=dec.put('add',u4,m3)
    z=dec.put('sub',u3,m4)
    w=dec.put('add',u4,m7) if alternate else dec.put('add',u3,m5)
    return (left.ops,[a,b,s4,d,s1,s2,s3]), (right.ops,[e,g,h,t4,t1,t2,t3]), (dec.ops,[x,y,z,w])

def reorder(xs):
    return [xs[i] for i in (0,2,1,3)]

def rotate(tile, flips, cycle, transpose, alternate, reverse_order):
    rows,inner,cols = [seq[::-1] if bit else seq for seq,bit in zip(tile[:3],flips)]
    outs = dict(zip(it.product(tile[0],tile[2]),tile[3]))
    a=[4*i+k for i,k in it.product(rows,inner)]
    b=[16+4*k+j for k,j in it.product(inner,cols)]
    outputs=[outs[i,j] for i,j in it.product(rows,cols)]
    if transpose:
        a,b=reorder(b),reorder(a)
        outputs=reorder(outputs)
    L,R,D=standard(alternate)
    g=Graph(32+len(base.ops),reverse_order)
    if cycle==1:
        left=g.adjoint(D[0],[(v,1) for v in reorder(a)],D[1],7)
        right=g.forward(L[0],[(v,1) for v in b],L[1])
        decode=R
    else:
        left=g.forward(R[0],[(v,1) for v in a],R[1])
        right=g.adjoint(D[0],[(v,1) for v in reorder(b)],D[1],7)
        decode=L
    products=[(g.put('mul',x,y),s*t) for (x,s),(y,t) in zip(left,right)]
    results=reorder(g.adjoint(decode[0],products,decode[1],4))
    assert all(s==1 for _,s in results)
    remap={v:target for (v,_),target in zip(results,outputs)}
    new=[SSAOp(o.code,remap.get(o.dest,o.dest),tuple(remap.get(v,v) for v in o.srcs)) for o in g.ops]
    removed=set(outputs)
    removed.update(s for v in outputs for s in base.ops[v-32].srcs)
    old=[o for o in base.ops if o.dest not in removed]
    return old,new

def run(args):
    rng=random.Random(440)
    best=1500
    seen=set()
    start=time.monotonic()
    tested=0
    while time.monotonic()-start<args.seconds:
        idx = args.tile if args.tile is not None else tested%len(tiles)
        settings = (tuple(rng.randrange(2) for _ in range(3)),rng.randrange(1,3),
                    rng.randrange(2),rng.randrange(2),rng.randrange(2))
        try:
            old,new=rotate(tiles[idx],*settings)
        except AssertionError:
            tested+=1
            continue
        style=(rng.uniform(1,18),rng.uniform(.1,1.4),rng.uniform(0,8),rng.uniform(0,10))
        q=splice(old,new,rng,style)
        tested+=1
        if tuple(q.ops) in seen:
            continue
        seen.add(tuple(q.ops))
        ir,cost,exact=measure(q,cutoff=best-1,limit=.6)
        if ir:
            best=cost
            Path(args.output).write_text(ir)
            print('best',cost,'tile',idx,'settings',settings,'trace',len(seen),'exact',exact,flush=True)
    print('done',best,'traces',len(seen),'settings',tested,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('output')
    p.add_argument('--tile',type=int)
    p.add_argument('--seconds',type=float,default=85)
    run(p.parse_args())
