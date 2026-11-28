from base import *

def pack(path):
    p,_=ea.parse_ir_to_ssa(path.read_text())
    code={'copy':0,'mul':1,'add':2,'sub':3}
    with (W/(path.stem+'.in')).open('w') as f:
        print(len(p.ops),file=f)
        for o in p.ops:
            print(code[o.code],o.srcs[0],o.srcs[1] if len(o.srcs)>1 else -1,file=f)
        print(*p.outputs,file=f)

def unpack(line, outs):
    score,count,*fields=map(int,line.split())
    codes=['copy','mul','add','sub']
    ops=[ea.SSAOp(codes[c],d,(a,) if b==-1 else (a,b))
         for c,d,a,b in zip(*[iter(fields)]*4)]
    assert len(ops)==count
    return score,ea.canonicalize_ssa(ea.SSAProgram(ops,outs))

if __name__=='__main__':
    if sys.argv[1]=='pack':
        for p in sys.argv[2:]:
            pack(Path(p))
        p0=np.load(next(A.glob('attempt_0060*/work/all_masks_certificate.npz')))['prices']/1e6
        others=[np.load(p) for p in sorted(A.glob('attempt_0069*/work/dual_503*.npy'))[::3]]
        for name, ps in [('pool',[p0,*others]),('single',[p0]),('tail',others)]:
            with (W/(name+'.duals')).open('w') as f:
                print(len(ps),file=f)
                for p in ps:
                    print(0,*np.rint(p*1000).astype(int),file=f)
    else:
        seed=Path(sys.argv[1])
        paths=sys.argv[2:-1]
        limit=int(sys.argv[-1])
        _,outs=ea.parse_ir_to_ssa(seed.read_text())[0].ops,ea.parse_ir_to_ssa(seed.read_text())[0].outputs
        rows=sorted(set(line for path in paths for line in Path(path).read_text().splitlines() if line))
        if __import__('os').environ.get('NEAR'):
            baseprog=ea.parse_ir_to_ssa(seed.read_text())[0]
            def key(line):
                rank, p=unpack(line,outs)
                diff=sum(a.code!=b.code or sorted(a.srcs)!=sorted(b.srcs) for a,b in zip(baseprog.ops,p.ops))
                return rank + 160*diff, rank
            rows.sort(key=key)
        else:
            rows.sort(key=lambda line:int(line.split(' ',1)[0]))
        print('queued',len(rows),'bounds',rows[0].split(' ',1)[0] if rows else None,flush=True)
        best=999
        for i,line in enumerate(rows[:limit]):
            lb,p=unpack(line,outs)
            sol,cost,opt=ea.solve_tier_exact(p,max_tier=8,time_limit=2)
            print('allocation',i,lb,cost,opt,bool(sol),flush=True)
            if sol and cost<=best:
                ir=ea.emit_ir_from_ssa(p,sol)
                assert ea.verify_and_score_ir(ir)==cost
                if cost<=665 or cost<best:
                    (W/f'{Path(paths[0]).stem}_alloc{i}_{cost}.ir').write_text(ir)
                best=cost
                if cost<665:
                    break
