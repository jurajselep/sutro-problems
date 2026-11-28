"""Joint ordered-slot route master and direct physical allocator."""
import argparse
import ctypes
import os
from collections import Counter
from math import isqrt
from pathlib import Path
import sys
import time
import warnings

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, OptimizeWarning, milp
from scipy.sparse import csc_matrix
from scipy.optimize._highspy._core import _Highs, HighsStatus, HighsModelStatus

W = Path(__file__).resolve().parent
A = W.parent.parent
sys.path.insert(0, str(next(A.glob("attempt_0009*/work"))))
import exact_alloc as ea

N, T = 144, int(os.environ.get("ROUTE_TIERS", 7))
CAP = np.arange(1, 2*T, 2)
lib = ctypes.CDLL(str(W/f"slots{T}.so"))
ptr = lambda typ: np.ctypeslib.ndpointer(dtype=typ, flags="C_CONTIGUOUS")
lib.price.argtypes = [ctypes.c_int]*3 + [ptr(np.int32)]*4 + [ptr(np.float64)]*3 + [ptr(np.uint8)]*3
lib.price.restype = None
warnings.filterwarnings("ignore", category=OptimizeWarning)

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit

def tier(mask):
    return (mask & -mask).bit_length()

class Model:
    def __init__(self, path, extra):
        program, addr = ea.parse_ir_to_ssa(path.read_text())
        self.events = []
        root = {r:r for r in range(32)}
        concrete = []
        r = 32
        for i, op in enumerate(program.ops):
            for _ in range(extra[i]):
                self.events.append(None)
                concrete.append(None)
            ss = tuple(root[s] for s in op.srcs)
            if op.code == "copy":
                root[op.dest] = ss[0]
                self.events.append(None)
            else:
                root[op.dest] = r
                self.events.append((op.code, r, ss))
                r += 1
            concrete.append(op)
        for _ in range(extra[len(program.ops)]):
            self.events.append(None)
            concrete.append(None)
        assert r == N
        self.outs = tuple(root[s] for s in program.outputs)
        self.cuts = cuts = len(self.events)+1
        assert cuts <= 512
        self.birth = np.zeros(N,np.int32)
        self.last = np.zeros(N,np.int32)
        self.reads = np.zeros((N,cuts),np.int32)
        self.slots = np.array([e is None for e in self.events]+[False], np.int32)
        last, birth = {}, {r:0 for r in range(32)}
        for k, op in enumerate(concrete):
            if op is None:
                continue
            birth[op.dest] = k+1
            last.update((s,k) for s in op.srcs)
            if op.code != "copy":
                self.birth[root[op.dest]] = k+1
                for s in op.srcs:
                    self.last[root[s]] = k
                    self.reads[root[s],k] += 1
        for s in program.outputs:
            last[s] = cuts-1
            self.last[root[s]] = cuts-1
            self.reads[root[s],-1] += 1
        assert np.all(self.last>=self.birth)
        self.baseline = np.zeros((N,cuts),np.uint8)
        self.need = np.zeros_like(self.baseline)
        self.ban = np.zeros_like(self.baseline)
        for v,end in last.items():
            m = 1 << isqrt(addr[v]-1)
            subset = self.baseline[root[v],birth[v]:end+1]
            subset |= m
        self.cap = np.r_[np.tile(CAP,cuts),np.ones(cuts)]
        self.inds, self.starts, self.costs, self.columns = [], [0], [], []
        self.seen = [set() for _ in range(N)]

    def add(self, r, path):
        path = bytes(path)
        if path in self.seen[r]:
            return
        self.seen[r].add(path)
        self.columns.append((r,path))
        self.inds.append(r)
        prior = 0
        cost = 0
        for k, mask in enumerate(path,int(self.birth[r])):
            assert mask
            new = mask & ~prior
            if prior and new:
                assert self.slots[k-1] and new.bit_count()==1
                self.inds.append(N+self.cuts*T+k-1)
                cost += tier(prior)
            self.inds.extend(N+k*T+tier(b)-1 for b in bits(mask))
            cost += int(self.reads[r,k])*tier(mask)
            prior = mask
        self.costs.append(cost)
        self.starts.append(len(self.inds))

    def add_paths(self, paths):
        for r in range(N):
            self.add(r,paths[r,self.birth[r]:self.last[r]+1])

    def price(self, fees, width):
        minima = np.empty(N)
        paths = np.zeros((N,self.cuts),np.uint8)
        lib.price(N,self.cuts,width,self.birth,self.last,self.reads,self.slots,
                  np.asarray(fees[:self.cuts*T]), np.asarray(fees[self.cuts*T:]),
                  minima,paths,self.need,self.ban)
        return minima,paths

    def matrix(self):
        return csc_matrix((np.ones(len(self.inds)),self.inds,self.starts),
                          shape=(N+len(self.cap),len(self.columns)))

    def emit(self, selected):
        masks = np.zeros_like(self.baseline)
        for r,path in selected:
            masks[r,self.birth[r]:self.last[r]+1] = list(path)
        live = {}
        def allocate(requests):
            occupied = set(live.values())
            for r,b in requests:
                t = tier(b)
                addr = next(a for a in range((t-1)**2+1,t*t+1) if a not in occupied)
                live[r,b] = addr
                occupied.add(addr)
        allocate((r,int(masks[r,0])) for r in range(32))
        result = [",".join(str(live[r,int(masks[r,0])]) for r in range(32))]
        for k,event in enumerate(self.events):
            if event is not None:
                code,r,operands = event
                source = [live[s, int(masks[s,k]) & -int(masks[s,k])] for s in operands]
            else:
                created = [(r,b) for r in range(N) for b in bits(int(masks[r,k+1]) & ~int(masks[r,k]))]
                assert len(created)<=1
                if created:
                    r,b = created[0]
                    before = int(masks[r,k])
                    source = [live[r,before & -before]]
                    code = "copy"
                else:
                    code = None
            live = {(r,b):addr for (r,b),addr in live.items() if masks[r,k+1]&b}
            requests = [(r,b) for r in range(N) for b in bits(int(masks[r,k+1])) if (r,b) not in live]
            assert len(requests) == (code is not None)
            allocate(requests)
            if code is not None:
                result.append(f"{code} "+",".join(map(str,[live[requests[0]],*source])))
        result.append(",".join(str(live[r,int(masks[r,-1]) & -int(masks[r,-1])]) for r in self.outs))
        return "\n".join(result)+"\n"

def dyadic_bound(model, dual, width):
    scale = 1 << 20
    fees = np.rint(np.maximum(0,dual)*scale).astype(np.int64)
    # All DP candidates are bounded by this sum. With the scale chosen here,
    # every arithmetic step of the binary64 pricing is exact.
    assert int(fees.sum()) + 2*T*model.cuts*scale < 1<<52
    minima,_ = model.price(fees.astype(float)/scale,width)
    costs = minima * scale
    assert np.all(costs == np.rint(costs))
    return int(np.rint(costs).astype(np.int64).sum() - fees@model.cap),scale

def previous_dual(model):
    cert = next(A.glob("attempt_0060*/work/all_masks_certificate.npz"))
    obj = np.load(cert)
    old = obj["prices"].reshape(-1,7)/int(obj["scale"])
    old = np.pad(old, ((0,0),(0,T-7)))
    fees = np.zeros(len(model.cap))
    arithmetic = 0
    for k in range(model.cuts):
        if k and model.events[k-1] is not None:
            arithmetic += 1
        # Previous proof alternates post-write and pre-read cuts.
        if k == 0 or model.events[k-1] is not None:
            fees[k*T:(k+1)*T] += old[2*arithmetic]
        if k == model.cuts-1 or model.events[k] is not None:
            fees[k*T:(k+1)*T] += old[2*arithmetic+1]
    return fees

def search(path, extra, width, iterations, label, warm=None, cutoff=664, perturb=.02):
    start = time.monotonic()
    m = Model(path,extra)
    m.add_paths(m.baseline)
    baseline = m.emit(m.columns)
    score = ea.verify_and_score_ir(baseline)
    assert score == sum(m.costs)
    assert np.all(m.matrix()[N:] @ np.ones(N) <= m.cap)
    witness = W/f"{label}_baseline.ir"
    witness.write_text(baseline)
    print("baseline",label,score,"slots",m.slots.sum(),"width",width,flush=True)
    for r in range(N):
        for t in range(T):
            m.add(r,bytes([1<<t])*(m.last[r]-m.birth[r]+1))
    if warm is None:
        warm = previous_dual(m)
    vals,paths = m.price(warm,width)
    bound = float(vals.sum()-warm@m.cap)
    if bound > cutoff + 1e-6:
        num,scale = dyadic_bound(m,warm,width)
        print("screen",label,num,scale,flush=True)
        if num > cutoff*scale:
            return bound,float("inf"),score
    m.add_paths(paths)
    rng = np.random.default_rng(255)
    best_dual = warm
    _Highs.resetGlobalScheduler(True)
    solver = _Highs()
    solver.setOptionValue("output_flag", False)
    solver.setOptionValue("threads", 1)
    solver.setOptionValue("presolve", "off")
    solver.setOptionValue("solver", "simplex")
    nr = N+len(m.cap)
    lower = np.r_[np.ones(N), np.full(len(m.cap),-np.inf)]
    upper = np.r_[np.ones(N), m.cap]
    assert solver.addRows(nr, lower, upper, 0, [], [], []) == HighsStatus.kOk
    loaded = 0
    for it in range(iterations):
        count = len(m.columns)-loaded
        offset = m.starts[loaded]
        starts = np.asarray(m.starts[loaded:-1], dtype=np.int32)-offset
        indices = m.inds[offset:]
        status = solver.addCols(count, m.costs[loaded:], np.zeros(count),
                                np.full(count,np.inf), len(indices), starts,
                                indices, np.ones(len(indices)))
        assert status == HighsStatus.kOk
        loaded += count
        assert solver.run() == HighsStatus.kOk
        assert solver.getModelStatus() == HighsModelStatus.kOptimal
        objective = solver.getObjectiveValue()
        marginal = np.asarray(solver.getSolution().row_dual)
        p = np.maximum(0., -marginal[N:])
        values,paths = m.price(p,width)
        trial_bound = float(values.sum()-p@m.cap)
        if trial_bound >= bound - 1e-9:
            bound,best_dual = trial_bound,p
        if it == 0 or (it+1)%10 == 0:
            print("iteration",label,it+1,len(m.columns),round(bound,6),round(objective,6),flush=True)
        if bound > cutoff + 1e-6 or objective-values.sum()+p@m.cap<1e-7 or it+1==iterations:
            break
        before = len(m.columns)
        m.add_paths(np.where((values<marginal[:N]-1e-7)[:,None],paths,m.baseline))
        assert len(m.columns) > before
        if perturb and it%4==0:
            _,alt = m.price(np.maximum(0,p+rng.uniform(-perturb,perturb,len(p))),width)
            m.add_paths(alt)
    np.save(W/f"{label}_dual.npy",best_dual)
    num,scale = dyadic_bound(m,best_dual,width)
    print("replay",label,num,scale,flush=True)
    print("master",label,it+1,len(m.columns),round(bound,6),round(objective,6),
          round(time.monotonic()-start,3),flush=True)
    if objective > cutoff+1e-6 or num > cutoff*scale:
        return bound,objective,score
    mat = m.matrix()
    integer = milp(m.costs,integrality=np.ones(len(m.columns)),bounds=Bounds(0,1),
                   constraints=LinearConstraint(mat,np.r_[np.ones(N),np.full(len(m.cap),-np.inf)],
                                                np.r_[np.ones(N),m.cap]),
                   options={"time_limit":12,"threads":1,"mip_rel_gap":0})
    print("integer",label,integer.status,integer.fun,flush=True)
    if integer.x is not None:
        chosen = [col for col,x in zip(m.columns,integer.x) if x>.5]
        ir = m.emit(chosen)
        score = ea.verify_and_score_ir(ir)
        assert score == round(integer.fun)
        (W/f"{label}_selected_{score}.ir").write_text(ir)
        print("emitted",label,score,flush=True)
        if score < 665:
            (W/f"winner_{label}.ir").write_text(ir)
    return bound,objective,score

def menu(path, kind):
    prog,_ = ea.parse_ir_to_ssa(path.read_text())
    ops = prog.ops
    slots = [i for i,o in enumerate(ops) if o.code=="copy"]
    if kind == "fixed":
        return Counter()
    if kind == "near":
        return Counter(i for i in range(len(ops)+1) if any(abs(i-j)<=1 for j in slots))
    if kind == "tail":
        tags = ea.decompile_semantics(prog)
        focus = {("A",1,3),("A",2,3),("B",3,0)}
        critical = [i for i,o in enumerate(ops) if any(tags[s] in focus for s in o.srcs)]
        return Counter(i for i in range(len(ops)+1) if any(abs(i-j)<=1 for j in critical))
    if kind == "all":
        return Counter(range(len(ops)+1))
    if kind == "dense":
        return Counter({i:2 for i in range(len(ops)+1)})
    raise ValueError(kind)

if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("seed",type=Path)
    cli.add_argument("menu")
    cli.add_argument("label")
    cli.add_argument("--width",type=int,default=2)
    cli.add_argument("--iterations",type=int,default=100)
    cli.add_argument("--cutoff",type=int,default=664)
    args = cli.parse_args()
    search(args.seed,menu(args.seed,args.menu),args.width,args.iterations,args.label,cutoff=args.cutoff)
