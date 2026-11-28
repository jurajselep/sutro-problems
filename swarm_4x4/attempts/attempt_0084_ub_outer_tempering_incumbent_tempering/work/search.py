from tiles import *
import random
import time
from collections import Counter

def gadget(tile, flips=(0,0,0), kind='winograd'):
    rows, inner, cols, outputs = tile
    rows, inner, cols = [seq[::-1] if flip else seq for seq,flip in zip((rows,inner,cols),flips)]
    output = dict(zip(it.product(tile[0],tile[2]),outputs))
    a,b,c,d = [4*i+k for i,k in it.product(rows,inner)]
    e,f,g,h = [16+4*k+j for k,j in it.product(inner,cols)]
    x,y,z,w = [output[i,j] for i,j in it.product(rows,cols)]
    ops = []
    def put(code,l,r,dest=None):
        if dest is None:
            dest = 32+len(base.ops)+len(ops)
        ops.append(SSAOp(code,dest,(l,r)))
        return dest
    def add(l,r,dest=None): return put('add',l,r,dest)
    def sub(l,r,dest=None): return put('sub',l,r,dest)
    def mul(l,r): return put('mul',l,r)
    if 'transpose' in kind:
        a,b,c,d,e,f,g,h=e,g,f,h,a,c,b,d
        y,z=z,y
    if kind.startswith('winograd'):
        s1=add(c,d); s2=sub(s1,a); s3=sub(a,c); s4=sub(b,s2)
        t1=sub(f,e); t2=sub(h,t1); t3=sub(h,f); t4=sub(t2,g)
        m1=mul(a,e); m2=mul(b,g); m3=mul(s4,h); m4=mul(d,t4)
        m5=mul(s1,t1); m6=mul(s2,t2); m7=mul(s3,t3)
        add(m1,m2,x)
        u2=add(m1,m6); u3=add(u2,m7); u4=add(u2,m5)
        add(u4,m3,y); sub(u3,m4,z)
        if kind.endswith("alt"):
            add(u4,m7,w)
        else:
            add(u3,m5,w)
    else:
        m1=mul(add(a,d),add(e,h)); m2=mul(add(c,d),e)
        m3=mul(a,sub(f,h)); m4=mul(d,sub(g,e))
        m5=mul(add(a,b),h); m6=mul(sub(c,a),add(e,f))
        m7=mul(sub(b,d),add(g,h))
        add(sub(add(m1,m4),m5),m7,x); add(m3,m5,y)
        add(m2,m4,z); add(add(sub(m1,m2),m3),m6,w)
    return ops

def prepare(tile, flips, kind):
    new = gadget(tile,flips,kind)
    removed = set(tile[3])
    for v in tile[3]:
        op = base.ops[v-32]
        assert op.code == 'add'
        assert all(base.ops[s-32].code == 'mul' for s in op.srcs)
        removed.update(op.srcs)
    for op in base.ops:
        if op.dest not in removed:
            assert not (set(op.srcs) & (removed - set(tile[3])))
    old = [op for op in base.ops if op.dest not in removed]
    preferred = {v:float(v) for v in tile[3]}
    for op in reversed(new):
        for src in op.srcs:
            preferred[src] = min(preferred.get(src,1e9), preferred[op.dest] - .1)
    return old,new,[preferred[op.dest] for op in new]

def schedule(old,new,preferred,routes,canonical=True):
    # Retain the surrounding trace order. New dependencies may pull tile
    # operations forward when a surrounding consumer is reached.
    staged = {op.dest:op for op in new}
    aliases = {v:[v] for v in range(32)}
    home = {v:v for v in range(32)}
    last = {}
    for op in old:
        for s in op.srcs:
            last[s] = op.dest
    out = []
    done = set()
    pos = dict(zip((op.dest for op in new), preferred))
    def insert(v, time):
        if v not in staged or v in done:
            return
        op = staged[v]
        for src in op.srcs:
            insert(src,time)
        srcs = []
        for src in op.srcs:
            if src < 32:
                choices = aliases[src]
                active = [c for c in choices if last.get(c,-1) >= time]
                route = routes.get((v,src),0)
                src = (active[-1] if active else choices[0]) if route == 0 else (choices[0] if route == 1 else choices[-1])
            srcs.append(src)
        out.append(SSAOp(op.code,v,tuple(srcs)))
        done.add(v)
    ranked = sorted(new,key=lambda op:pos[op.dest])
    p = 0
    for op in old:
        while p < len(ranked) and pos[ranked[p].dest] <= op.dest:
            insert(ranked[p].dest,op.dest)
            p+=1
        for src in op.srcs:
            insert(src,op.dest)
        out.append(op)
        if op.code == 'copy' and op.srcs[0] in home:
            v = home[op.srcs[0]]
            aliases[v].append(op.dest)
            home[op.dest] = v
    for v in base.outputs:
        insert(v,1e9)
    result = SSAProgram(out,base.outputs)
    return canonicalize_ssa(result) if canonical else result

def measure(prog, cutoff=None, limit=1):
    assignment,cost,exact = solve_tier_exact(prog,cutoff=cutoff,time_limit=limit)
    if assignment is None:
        return None,cost,exact
    ir = emit_ir_from_ssa(prog,assignment)
    assert verify_and_score_ir(ir)==cost
    return ir,cost,exact

def breakdown(ir):
    _,ops,outputs = mm._parse(ir)
    counts=Counter(code for code,_ in ops)
    costs=Counter()
    for code,args in ops:
        costs[code]+=sum(addr_cost(a) for a in args[1:])
    costs['exit']=sum(map(addr_cost,outputs))
    return dict(counts),dict(costs)

if __name__ == '__main__':
    tile=sorted(tiles,key=lambda x:max(x[3])-min(x[3]))[0]
    old,new,preferred=prepare(tile,(0,0,0),'winograd')
    ir,cost,exact=measure(schedule(old,new,preferred,{}))
    print(tile,cost,exact,breakdown(ir))
    print('control',verify_and_score_ir(Path('work/incumbent.ir').read_text()),breakdown(Path('work/incumbent.ir').read_text()))
    Path('work/first.ir').write_text(ir)
