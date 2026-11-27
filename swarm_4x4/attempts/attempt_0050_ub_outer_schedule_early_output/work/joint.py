"""Make a suffix search instance and canonically verify / exactly color its finalists."""
from pathlib import Path
import sys, os, json
W=Path(__file__).resolve().parent
A=W.parents[1]
sys.path.insert(0,str(next(A.glob('attempt_0009*/work'))))
import exact_alloc as ea

def setup(cut, seed):
    ir=Path(seed).read_text()
    pg,addr=ea.parse_ir_to_ssa(ir)
    sem=ea.decompile_semantics(pg)
    live={addr[v]:v for v in range(32)}
    for op in pg.ops[:cut]:
        live[addr[op.dest]]=op.dest
    generated=0
    for op in pg.ops[:cut]:
        tag=sem[op.dest]
        if op.code=='mul':
            generated |= tag[2] << (tag[1]*4)
    needed=set()
    for c in range(16):
        for k in range(4):
            if not (generated >> (4*c+k)) & 1:
                needed.update([('A',c//4,k),('B',k,c%4)])
    boundaries={}
    for a,v in live.items():
        tag=sem[v]
        if tag not in needed and tag[0]!='C':
            continue
        if tag not in boundaries or a<boundaries[tag]:
            boundaries[tag]=a
    # Discard partial products already included in any surviving larger partial.
    for tag in list(boundaries):
        ty,c,m=tag
        if ty=='C' and any(('C',c,n) in boundaries and n!=m and m&n==m for n in range(1,16)):
            del boundaries[tag]
    for c in range(16):
        cov=[m for ty,cc,m in boundaries if ty=='C' and cc==c]
        assert sum(cov)==(generated>>(c*4)&15) and sum(m.bit_count() for m in cov)==(generated>>(c*4)&15).bit_count(),(c,cov)
    assert needed<=boundaries.keys()
    cost=sum(ea.addr_cost(addr[s]) for op in pg.ops[:cut] for s in op.srcs)
    boundary={}
    for (ty,x,y),a in boundaries.items():
        idx=4*x+y if ty=='A' else 16+4*x+y if ty=='B' else 32+16*x+y
        boundary[idx]=a
    return ir.splitlines()[:cut+1], cost, ((1<<64)-1)^generated, boundary

def make(cut, seed):
    _,cost,remaining,boundary=setup(cut,seed)
    print(cost,remaining,len(boundary))
    for i,a in boundary.items():
        print(i,ea.addr_cost(a))

def check(cut,seed,path,polish):
    prefix,_,_,mem=setup(cut,seed)
    best=10000
    seen=set()
    for n,line in enumerate(Path(path).read_text().splitlines()):
        if not line or line.startswith('#'): continue
        cost,*ops=map(int,line.split())
        assert len(ops)%5==0
        mem0=mem.copy()
        lines=prefix.copy()
        recipe=[]
        for off in range(0,len(ops),5):
            code,x,y,d,t=ops[off:off+5]
            locx=mem0[x]
            locy=mem0[y] if code!=2 else None
            if code==1:
                del mem0[x],mem0[y]
            elif code==0:
                if off+5==len(ops): raise ValueError('unfinished')
                future=ops[off+5:]
                for a in (x,y):
                    if not any(a in future[j+1:j+3] for j in range(0,len(future),5)):
                        del mem0[a]
            else:
                del mem0[x]
            free=set(range((t-1)**2+1,t*t+1))-set(mem0.values())
            assert free,(off,x,y,d,t,mem0)
            mem0[d]=target=min(free)
            lines.append(f'{"mul add copy".split()[code]} {target},{locx}'+(f',{locy}' if code!=2 else ''))
            recipe.append((code,x,y,d))
        lines.append(','.join(str(mem0[32+16*c+15]) for c in range(16)))
        ir='\n'.join(lines)+'\n'
        sc=ea.verify_and_score_ir(ir)
        assert sc==cost,(sc,cost)
        if sc<best:
            print('physical',n,sc,flush=True)
            (W/f'{Path(path).stem}_physical.ir').write_text(ir)
            best=sc
        key=tuple(recipe)
        if polish and key not in seen:
            seen.add(key)
            pg=ea.canonicalize_ssa(ea.parse_ir_to_ssa(ir)[0])
            ass,new,exact=ea.solve_tier_exact(pg,max_tier=7,time_limit=0.4,cutoff=min(668,best+1))
            if ass:
                ir=ea.emit_ir_from_ssa(pg,ass)
                assert ea.verify_and_score_ir(ir)==new
                if new<=best:
                    print('exact',n,new,exact,flush=True)
                    (W/f'{Path(path).stem}_exact.ir').write_text(ir)
                    best=new
        if best<667:
            (W/'improved.ir').write_text(ir)
            break

if __name__=='__main__':
    mode,cut,seed,*args=sys.argv[1:]
    if mode=='make': make(int(cut),seed)
    else: check(int(cut),seed,args[0],bool(int(args[1])))
