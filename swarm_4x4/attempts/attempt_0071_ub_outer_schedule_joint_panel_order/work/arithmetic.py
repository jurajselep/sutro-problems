"""Price arbitrary copies after changing the order of two output packets."""
import ctypes
from itertools import combinations, permutations, product, islice
from pathlib import Path
import sys
import time
import warnings
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csc_matrix, vstack
from dual import ea
warnings.filterwarnings('ignore',message='Unrecognized options')
W=Path(__file__).resolve().parent
R,T,K=144,7,226
cap=np.tile([1,3,5,7,9,11,R],K)
lib=ctypes.CDLL(str(W/'liball_masks.so'))
ptr=lambda d: np.ctypeslib.ndpointer(dtype=d,flags='C_CONTIGUOUS')
lib.price_masks.argtypes=[ptr(d) for d in [np.float64,np.int32,np.int32,np.int32,np.float64,np.int32]]
lib.price_integer.argtypes=[ptr(d) for d in [np.int64,np.int32,np.int32,np.int32,np.int64]]+[ctypes.c_int64]
rng=np.random.default_rng(7103)

def tier(mask):
    return (int(mask)&-int(mask)).bit_length()

def build_data(path):
    p,physical=ea.parse_ir_to_ssa(path.read_text())
    _,birth,last,_,_,_=ea.extract_liveness_and_cliques(p)
    root={i:i for i in range(32)}
    ops,clock=[],[0]
    for i,o in enumerate(p.ops):
        if o.code=='copy':
            root[o.dest]=root[o.srcs[0]]
            continue
        root[o.dest]=32+len(ops)
        ops.append((o.code,tuple(root[v] for v in o.srcs)))
        clock.extend([i,i+1])
    clock.append(len(p.ops))
    assert len(ops)==112
    out=tuple(root[v] for v in p.outputs)
    begin=np.array([0]*32+[2*g+2 for g in range(112)],dtype=np.int32)
    reads=np.zeros((R,K),dtype=np.int32)
    end=begin.copy()
    for g,ss in enumerate([s for _,s in ops]+[out]):
        for v in ss:
            reads[v,2*g+1]+=1
            end[v]=2*g+1
    states=np.zeros((R,K),dtype=np.int32)
    for v,a in physical.items():
        mask=1<<min(6,int(np.ceil(np.sqrt(a)))-1)
        for k,g in enumerate(clock):
            if birth[v]<=g<last[v]:
                states[root[v],k]|=mask
    for r in range(R):
        assert all(states[r,begin[r]:end[r]+1]),(r,states[r],begin[r],end[r])
    return ops,out,begin,end,reads,states

def run(path, iterations, cutoff):
    arithmetic,out,begin,end,reads,base=build_data(path)
    def price(p):
        m=np.zeros(R)
        s=np.zeros((R,K),dtype=np.int32)
        lib.price_masks(np.ascontiguousarray(p),begin,end,reads,m,s)
        return m,s

    # Create a master column for each distinct history.
    cols,keys,indices,starts,costs=[],[set() for _ in range(R)],[],[0],[]
    def add(r,states):
        key=bytes(np.asarray(states[begin[r]:end[r]+1],dtype=np.uint8))
        if key in keys[r]:return False
        keys[r].add(key)
        cost,prior=0,0
        indices.append(r)
        for k,mask in enumerate(key,int(begin[r])):
            missing=mask & ~prior
            if prior and k%2 and missing:
                n=missing.bit_count()
                cost+=min(tier(prior)+(n-1)*min(tier(prior),tier(missing)),tier(prior)+n)
            cost+=tier(mask)*reads[r,k]
            prior=mask
            while mask:
                i=tier(mask)-1
                indices.append(R+k*T+i)
                mask^=1<<i
        starts.append(len(indices))
        costs.append(int(cost))
        cols.append((r,key))
        return True

    for r in range(R):
        add(r,base[r])
        for t in range(T):
            add(r,np.full(K,1<<t,dtype=np.int32))
    print('trace',path,'base replica path cost',sum(costs[0::8]),flush=True)
    def matrix():
        return csc_matrix((np.ones(len(indices)),indices,starts),shape=(K*T+R,len(cols)))
    for i in range(iterations):
        mat=matrix()
        result=linprog(costs,A_eq=mat[:R],b_eq=np.ones(R),A_ub=mat[R:],b_ub=cap,
                       method='highs-ds',options={'threads':1})
        assert result.success,result.message
        p=np.maximum(0,-result.ineqlin.marginals)
        m,s=price(p)
        bound=m.sum()-p@cap
        if i%8==0 or bound>cutoff+1e-6:
            print(i,'master',result.fun,'priced',bound,'columns',len(cols),flush=True)
        if bound>cutoff+1e-6:
            scale=1_000_000
            ip=np.rint(p*scale).astype(np.int64);im=np.zeros(R,dtype=np.int64)
            lib.price_integer(ip,begin,end,reads,im,scale)
            ib=int(im.sum()-ip@cap)
            if ib>cutoff*scale:
                print('excluded exact dual',ib,'/',scale,flush=True);return
        new=sum(add(r,s[r]) for r in range(R) if m[r]<result.eqlin.marginals[r]-1e-7)
        if not new:break
        if i%3==0:
            for j in range(2):
                _,s=price(np.maximum(0,p+rng.uniform(-.05,.05,size=len(p))))
                for r in range(R):add(r,s[r])
    if result.fun>cutoff+1e-6:
        print('inconclusive, final restricted LP',result.fun,'priced',bound,flush=True);return
    mat=matrix()
    m=milp(costs,integrality=np.ones(len(cols)),bounds=Bounds(0,1),
           constraints=LinearConstraint(vstack([mat,csc_matrix(np.asarray(costs)[None,:])]),
                                        np.r_[np.ones(R),np.full(K*T+1,-np.inf)],
                                        np.r_[np.ones(R),cap,cutoff]),
           options={'time_limit':12,'threads':1})
    print('integer master',m.message,m.fun,flush=True)
    if m.x is None:return
    states={r:dict(enumerate(key,int(begin[r]))) for (r,key),x in zip(cols,m.x) if x>.5}
    realize(path,arithmetic,out,states,cutoff)

def realize(path,arithmetic,out,states,cutoff):
    groups=[]
    for g in range(113):
        pre=g*2+1
        group=[]
        for r,s in states.items():
            if pre not in s or pre-1 not in s:continue
            prior=s[pre-1]
            missing=s[pre]&~prior
            if not missing:continue
            a=tier(prior)
            ts=[t for t in range(1,8) if missing>>(t-1)&1]
            seq=[]
            if a+(len(ts)-1)*min(a,ts[0])>a+len(ts):
                seq.append((r,a,1));a=1
            for t in ts:
                seq.append((r,a,t));a=min(a,t)
            group.append(seq)
        groups.append(group)
    options=[list(permutations(g)) if len(g)<=4 else [g] for g in groups]
    for i,plan in enumerate(islice(product(*options),80)):
        locations={(r,tier(states[r][0])):r for r in range(32)}
        ops=[]
        def emit(code,src):
            v=32+len(ops)
            ops.append(ea.SSAOp(code,v,src))
            return v
        for g, bunch in enumerate(plan):
            pre=g*2+1
            for run in bunch:
                for r,a,b in run:
                    locations[r,b]=emit('copy',(locations[r,a],))
            if g==112:break
            code,src=arithmetic[g]
            r=32+g
            locations[r,tier(states[r][pre+1])]=emit(code,tuple(locations[v,tier(states[v][pre])] for v in src))
        pg=ea.canonicalize_ssa(ea.SSAProgram(ops,tuple(locations[v,tier(states[v][225])] for v in out)))
        a,z,exact=ea.solve_tier_exact(pg,max_tier=8,time_limit=1,cutoff=cutoff+1)
        print('realize',i,z,exact,flush=True)
        if a:
            ir=ea.emit_ir_from_ssa(pg,a)
            assert ea.verify_and_score_ir(ir)==z
            (W/f'history_{path.stem}.ir').write_text(ir)
            return

if __name__=='__main__':
    for path in sys.argv[3:]:
        run(Path(path),int(sys.argv[1]),int(sys.argv[2]))
