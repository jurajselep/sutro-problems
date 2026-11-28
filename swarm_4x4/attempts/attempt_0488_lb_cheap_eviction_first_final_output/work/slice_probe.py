"""Count the entry versions in the backward slice of each permanent-output block."""
from functools import cache
from itertools import combinations
import json
from pathlib import Path

WORK = Path(__file__).resolve().parent
SOURCE = WORK.parents[1] / "attempt_0323_lb_cheap_eviction_first_final_output/work/traces448.json"
CAPS = (4, 9, 16, 25)
PAIRS = tuple(combinations(range(1, 17), 2))
DIMS = (0, 8, 12, 16, 16, 20, 20, 24, 24, 24, 28, 28, 28, 32, 32, 32, 32)
RECTANGLES = tuple(
    (sum(cols << (4 * row) for row in range(4) if rows >> row & 1),
     4 * (rows.bit_count() + cols.bit_count()))
    for rows in range(16) for cols in range(16)
)

@cache
def shape(mask, q):
    return min(dim for rect, dim in RECTANGLES if (mask & ~rect).bit_count() <= q)

def build(inputs, events, exits):
    versions = {addr: (addr, -1, False, True) for addr in inputs}
    reads = []
    for pc, (op, dest, sources, q, _) in enumerate(events):
        reads.append(tuple(versions[a] for a in sources))
        versions[dest] = (dest, pc, q, op != "mul")
    return reads, [versions[a] for a in exits], [e[0] for e in events]

def entries(reads, outputs, lo, hi):
    stack = [v for v in outputs if lo <= v[1] < hi]
    seen, boundary = set(), set()
    while stack:
        value = stack.pop()
        if value in seen:
            continue
        seen.add(value)
        pc = value[1]
        if pc < lo:
            boundary.add(value)
        else:
            stack.extend(reads[pc])
    return boundary

def typed_entries(reads, outputs, ops, lo, hi):
    work = [(v,True) for v in outputs if lo <= v[1] < hi]
    seen = set()
    boundary = (set(),set())
    while work:
        value,quadratic = work.pop()
        if (value,quadratic) in seen:
            continue
        seen.add((value,quadratic))
        pc = value[1]
        if pc < lo:
            boundary[quadratic].add(value)
        elif ops[pc] == "mul":
            if quadratic:
                work.extend((u,False) for u in reads[pc])
        else:
            work.extend((u,quadratic) for u in reads[pc])
    return boundary

def scan(reads, outputs, ops, exact):
    cuts = [0] + sorted(v[1]+1 for v in outputs) + [len(reads)]
    raw = {s: sum(a>s and not q for row in reads for a,_,q,_ in row) for s in CAPS}
    scores = {s: {} for s in CAPS}
    previous = {s: {} for s in CAPS}
    typed = {s: {} for s in CAPS}
    tight_paid = {s: {} for s in CAPS}
    bounds = {}
    for i,j in combinations(range(len(cuts)),2):
        lo,hi = cuts[i],cuts[j]
        mask = sum(1<<k for k,v in enumerate(outputs) if lo <= v[1] < hi)
        full = {v for row in reads[lo:hi] for v in row if v[1] < lo}
        sliced = entries(reads, outputs, lo, hi)
        assert sliced <= full
        selected_l,selected_q = typed_entries(reads,outputs,ops,lo,hi)
        assert selected_l <= sliced and selected_q <= sliced
        for s in CAPS:
            local = sum(a>s and not q for row in reads[lo:hi] for a,_,q,_ in row)
            need = []
            for linears,quads in ((full,full),(sliced,sliced),(selected_l,selected_q)):
                q = sum(v[2] for v in quads)
                free = sum(l and (a <= s or q) for a,_,q,l in linears)
                dim = shape(mask,q) if exact else DIMS[max(0,mask.bit_count()-q)]
                need.append(max(0,dim-free))
                if exact:
                    assert need[-1] <= local, (s,i,j,need[-1],local)
            paid = sum(a > s and not q for a,_,q,_ in selected_l)
            if exact:
                assert need[-1] <= paid <= local, (s,i,j,need[-1],paid,local)
            bounds[s,i,j] = (*need, paid)
    for a,b in PAIRS:
        for s in CAPS:
            nodes = [bounds[s,0,a], bounds[s,a,b], bounds[s,b,17]]
            previous[s][a,b] = sum(x[0] for x in nodes)
            scores[s][a,b] = sum(x[1] for x in nodes)
            typed[s][a,b] = sum(x[2] for x in nodes)
            tight_paid[s][a,b] = sum(x[3] for x in nodes)
    return raw, previous, scores, typed, tight_paid

def verify_control(replay=scan):
    from itertools import product
    lines = (WORK.parent / "candidate/best_4x4.ir").read_text().splitlines()
    inputs, exits = [tuple(map(int,line.split(','))) for line in (lines[0],lines[-1])]
    mem = {a: {(i,)} for i,a in enumerate(inputs)}
    versions = {a: (a,-1,False,True) for a in inputs}
    reads = []
    ops = []
    for pc,line in enumerate(lines[1:-1]):
        op,args = line.split()
        ops.append(op)
        dest,*src = map(int,args.split(','))
        read = tuple(versions[a] for a in src)
        args = [mem[a] for a in src]
        if op == "mul":
            result = set()
            for u,v in product(*args):
                result.symmetric_difference_update({tuple(sorted(u+v))})
        elif op == "copy":
            result = args[0]
        else:
            result = args[0]^args[1]
        mem[dest] = result
        versions[dest] = (dest,pc,any(len(x)==2 and x[0]!=x[1] for x in result),
                          any(len(x)==1 for x in result))
        reads.append(read)
    for i,a in enumerate(exits):
        row,col = divmod(i,4)
        assert mem[a] == {(4*row+k,16+4*k+col) for k in range(4)}
    return replay(reads,[versions[a] for a in exits],ops,True)

if __name__ == "__main__":
    paths = json.loads(SOURCE.read_text())["paths"]
    records = [scan(*build(p["inputs"],p["events"],p["exits"]),False) for p in paths]
    for s in CAPS:
        for method in (1,2,3):
            common = max((min(r[method][s][pair]-r[0][s] for r in records),pair)
                         for pair in PAIRS)
            best = [max(r[method][s].values())-r[0][s] for r in records]
            print(s,method,"excluded",sum(x>0 for x in best),"common",common,
                  "best deficits",min(best),max(best))
    raw,prev,sliced,typed,paid = verify_control()
    for s in CAPS:
        gain,pair = max((typed[s][p]-prev[s][p],p) for p in PAIRS)
        print("control",s,"max gain",gain,"pair",pair,"floors",prev[s][pair],typed[s][pair],
              "best sliced",max(typed[s].values()),"actual",raw[s], "min paid",min(paid[s].values()))
