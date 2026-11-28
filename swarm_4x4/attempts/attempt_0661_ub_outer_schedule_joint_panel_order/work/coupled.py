"""Screen coupled product-order and reduction-tree changes by dynamic replica pricing."""
from collections import Counter
import hashlib
from itertools import combinations
import json
import random
import sys
from time import monotonic
from types import SimpleNamespace

from joint import CAP, PRICE, SCALE, TIERS, ea, np, route_data, solve, W

SOURCE = W/"pilot-best.ir"
BASE, PHYS = ea.parse_ir_to_ssa(SOURCE.read_text())
SEM = ea.decompile_semantics(BASE)
INDEX = {o.dest:i for i,o in enumerate(BASE.ops)}
PRODUCTS, SUMS = [[] for _ in range(16)], [[] for _ in range(16)]
for op in BASE.ops:
    if op.code != "copy":
        c = SEM[op.dest][1]
        (PRODUCTS if op.code=="mul" else SUMS)[c].append(op)
for group in PRODUCTS:
    group.sort(key=lambda o: SEM[o.dest][2])

ARGS = SimpleNamespace(slots="all",quadratic=True,seconds=4,mip=1,tag="coupled",quiet=True)
BASE_DATA,_,_,HORIZON = route_data(BASE,PHYS,ARGS.slots,ARGS.quadratic)
TRACKED = {r:(birth,times,old) for r,birth,times,_,_,old in BASE_DATA}
RNG = random.Random(661)


class Certificate:
    def __init__(self, grid):
        self.grid=grid
        self.offset=int(CAP @ grid[:,0])
        self.prices=np.zeros((HORIZON,TIERS),np.int32)
        self.prices[:-1]=np.diff(grid,axis=1).T
        self.prices[-1]=-grid[:,-1]
        self.output=np.zeros((HORIZON*16,6),np.int32)
        self.length=np.zeros(1,np.int32)
        self.cache={}
        self.hits=0
        self.calls=0

    def floor(self, data):
        bound=self.offset
        for r,birth,times,demand,allowed,old in data:
            key=(r,birth,times,old)
            if key not in self.cache:
                val=PRICE(HORIZON,birth,len(times),SCALE,demand,allowed,self.prices,
                          self.output,self.length)
                oldval=sum(t*k*SCALE + int(self.grid[t-1,b])-int(self.grid[t-1,a])
                           for a,b,t,_,k,_ in old)
                self.cache[key]=min(val,oldval)
                self.calls+=1
            else:
                self.hits+=1
            bound+=self.cache[key]
        return bound


def replace_tree(ops,c,tree):
    leaves=[o.dest for o in PRODUCTS[c]]
    leaves.extend(o.dest for o in SUMS[c])
    for old,(a,b) in zip(SUMS[c],ea.ALL_15_TREES[tree]):
        slot=next(i for i,o in enumerate(ops) if o.dest==old.dest)
        ops[slot]=ea.SSAOp("add",old.dest,tuple(sorted((leaves[a],leaves[b]))))


def legal(ops):
    seen=set(range(32))
    for op in ops:
        if any(v not in seen for v in op.srcs):
            return False
        seen.add(op.dest)
    return True


def key(ops):
    # Forget destination names after permutation, and ignore commutative operand order.
    remap={v:v for v in range(32)}
    encoded=[]
    for i,o in enumerate(ops):
        remap[o.dest]=32+i
        encoded.append((o.code,tuple(sorted(remap[v] for v in o.srcs))))
    return hashlib.sha256(repr(encoded).encode()).hexdigest()


def generate():
    swaps=[]
    for first,second in combinations((o for o in BASE.ops if o.code=="mul"),2):
        i,j=INDEX[first.dest],INDEX[second.dest]
        if j-i <= 14:
            swaps.append((i,j))
    # Test all allowed pure tree replacements and all short product exchanges first.
    for c in range(16):
        for tree in range(15):
            ops=list(BASE.ops)
            replace_tree(ops,c,tree)
            yield "tree",ops
    for i,j in swaps:
        ops=list(BASE.ops)
        ops[i],ops[j]=ops[j],ops[i]
        yield "exchange",ops
    while True:
        i,j=RNG.choice(swaps)
        ops=list(BASE.ops)
        affected=sorted({SEM[ops[i].dest][1],SEM[ops[j].dest][1]})
        if RNG.randrange(2):
            ops[i],ops[j]=ops[j],ops[i]
        else:
            if RNG.randrange(2):
                j,i=i,j
            ops.insert(j,ops.pop(i))
        for c in affected:
            replace_tree(ops,c,RNG.randrange(15))
        if RNG.randrange(2):
            c=RNG.choice(affected)
            target=RNG.choice(SUMS[c]).dest
            a=next(t for t,o in enumerate(ops) if o.dest==target)
            b=RNG.randrange(max(0,a-6), min(len(ops),a+7))
            ops.insert(b,ops.pop(a))
        yield "coupled",ops


def run(seconds):
    start=monotonic()
    seed=[]
    solve(ARGS,BASE,PHYS,seed)
    fixed=Certificate(seed[0])
    setup=monotonic()-start
    counts,models,minimum=Counter(),Counter(),{}
    seen={key(BASE.ops)}
    unique_by_kind=Counter()
    last=0
    best=664
    for kind,ops in generate():
        if monotonic()-start>seconds:
            break
        counts["draws"]+=1
        if not legal(ops):
            counts["illegal"]+=1
            continue
        identifier=key(ops)
        if identifier in seen:
            counts["repeat_traces"]+=1
            continue
        seen.add(identifier)
        unique_by_kind[kind]+=1
        pg=ea.SSAProgram(ops,BASE.outputs)
        data,_,_,horizon=route_data(pg,PHYS,ARGS.slots,ARGS.quadratic)
        assert horizon==HORIZON
        lb=fixed.floor(data)/SCALE
        minimum[kind]=min(lb,minimum.get(kind,lb))
        if lb > 663:
            counts["cached_dual_excluded"]+=1
        else:
            counts["joint_models"]+=1
            st={}
            solve(ARGS,pg,PHYS,stats=st)
            models["excluded" if st.get("bound",0)>663 else
                   f'mip_{st.get("mip_status","unresolved")}']+=1
            counts["columns"]+=st.get("distinct_columns",0)-st.get("setup_columns",0)
            counts["column_repeats"]+=st.get("repeated_columns",0)
            if "cost" in st:
                print(json.dumps({"witness":kind,"hash":identifier,**st}),flush=True)
                counts["colored_witnesses"]+=1
                if st["cost"]<best:
                    best=st["cost"]
                    (W/"coupled-winner.ir").write_text((W/"coupled-best.ir").read_text())
                    break
        if monotonic()-last>5:
            print(json.dumps(dict(seconds=monotonic()-start,setup=setup,unique=unique_by_kind,
                                  stats=counts,solves=models,min_price=minimum,
                                  cache_hits=fixed.hits,cache_misses=fixed.calls)),flush=True)
            last=monotonic()
    print(json.dumps(dict(final=True,seconds=monotonic()-start,setup=setup,unique=unique_by_kind,
                          stats=counts,solves=models,min_price=minimum,
                          cache_hits=fixed.hits,cache_misses=fixed.calls)),flush=True)


if __name__=="__main__":
    run(float(sys.argv[1]))
