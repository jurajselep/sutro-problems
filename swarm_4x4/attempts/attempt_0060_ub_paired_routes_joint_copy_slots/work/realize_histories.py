"""Turn selected tier paths into copy-bearing SSA, then solve the full interval coloring."""
import json
import sys
from collections import defaultdict
from itertools import product, permutations
from pathlib import Path
import numpy as np
import histories as h

W = h.W
ea = h.tp.ea
data = json.loads((W/"layout60.json").read_text())

def build(selected, orders=None):
    histories = {int(r): {k:int(m) for k,m in enumerate(s,int(h.begin[r]))}
                 for r,s in selected}
    reads = defaultdict(list)
    for r, route in enumerate(data["routes"]):
        for g, j, _ in route["leaves"]:
            reads[g].append((j,r))
    gap_copies = defaultdict(list)
    for r,s in histories.items():
        print_fork = False
        for k,m in s.items():
            if m.bit_count()==2:
                print_fork = True
            if k%2 or k-1 not in s:
                continue
            prev = s[k-1]
            missing = m & ~prev
            source = h.tier(prev)
            while missing:
                target = h.tier(missing)
                gap_copies[k//2].append((r,source,target))
                source = min(source,target)
                missing ^= 1<<(target-1)
        if print_fork and orders is None:
            print("overlap root",r,"cuts",[(k,m) for k,m in s.items() if m.bit_count()==2],
                  "uses",[(g,h.tier(s[g*2])) for g,_,_ in data["routes"][r]["leaves"]],flush=True)

    def emit(gap_orders):
        ops, tiers = [], [h.tier(histories[r][0]) for r in range(32)]
        ids = {(r,t):r for r,t in enumerate(tiers)}
        def op(code, sources, t):
            v = len(tiers)
            tiers.append(t)
            ops.append(ea.SSAOp(code,v,tuple(sources)))
            return v
        for g in range(113):
            for r, a, b in gap_orders.get(g, gap_copies[g]):
                ids[r,b] = op("copy",[ids[r,a]],b)
            ss = [ids[r,h.tier(histories[r][2*g])] for j,r in sorted(reads[g])]
            if g==112:
                outputs = tuple(ss)
                break
            code,_ = data["arithmetic"][g]
            r = g+32
            t = h.tier(histories[r][2*g+1])
            ids[r,t] = op(code,ss,t)
        return ea.SSAProgram(ops,outputs), tiers

    groups = {g for g, copies in gap_copies.items() if len(copies)>1}
    groups = sorted(groups)
    options = []
    for g in groups:
        copies = gap_copies[g]
        options.append([order for order in permutations(copies) if all(
            [x for x in order if x[0]==r]==[x for x in copies if x[0]==r]
            for r,_,_ in copies)])
    print("multiple-copy gaps",[(g,len(gap_copies[g]),len(a)) for g,a in zip(groups,options)],flush=True)
    for i, seq in enumerate(product(*options)):
        if i>=2048:
            break
        yield emit(dict(zip(groups,seq)))

def main():
    source = Path(sys.argv[1]) if len(sys.argv)>1 else W/"integer.npz"
    arr = np.load(source,allow_pickle=True)
    selected = arr["states"]
    if "x" in arr:
        assert np.sum(arr["x"]>.99999)==144
        selected = selected[arr["x"]>.99999]
    best = 10**9
    for i,(program,tiers) in enumerate(build(selected)):
        program = ea.canonicalize_ssa(program)
        assign,score,optimal = ea.solve_tier_exact(program,cutoff=666,max_tier=8,time_limit=2)
        if assign and score<best:
            ir = ea.emit_ir_from_ssa(program,assign)
            assert ea.verify_and_score_ir(ir)==score
            (W/"history_witness.ir").write_text(ir)
            best=score
        print("exact recolor",i,"score or LP bound",score,"optimal",optimal,"witness",bool(assign),flush=True)
        if assign and score<=665:
            break

if __name__=="__main__":
    main()
