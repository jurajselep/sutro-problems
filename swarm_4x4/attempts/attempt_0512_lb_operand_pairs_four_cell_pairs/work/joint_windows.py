"""Replay joint linear/exterior obligations and optimize disjoint read windows."""
import json
import sys
from pathlib import Path

def insert(basis, value):
    while value:
        lead = value.bit_length()
        if lead not in basis:
            basis[lead] = value
            return
        value ^= basis[lead]

def basis_of(values):
    basis = {}
    for value in values:
        insert(basis, value)
    return basis

def pairs(left, right):
    result = 0
    while left:
        i = (left & -left).bit_length() - 1
        left ^= 1 << i
        todo = right
        while todo:
            j = (todo & -todo).bit_length() - 1
            todo ^= 1 << j
            if i != j:
                result ^= 1 << (32 + 32 * min(i, j) + max(i, j))
    return result

def load_trace(path, include_exit=False):
    lines = path.read_text().splitlines()
    mem = {int(a): 1 << i for i, a in enumerate(lines[0].split(","))}
    trace = []
    for line in lines[1:]:
        if len(line.split()) != 2:
            continue
        op, args = line.split()
        dst, *src = map(int, args.split(","))
        vals = [mem[a] for a in src]
        if op == "mul":
            assert all(v.bit_length() <= 32 for v in vals)
            value = pairs(*vals)
        else:
            value = vals[0] if op == "copy" else vals[0] ^ vals[1]
        trace.append(dict(op=op, dst=dst, src=src, cells=[mem.get(a,0) for a in range(1,5)],
                          imports=[v for a,v in zip(src,vals) if op != "mul" and dst<=4<a],
                          reads=[v for a,v in zip(src,vals) if a<=4],
                          birth=value if dst<=4 and op=="mul" else 0,
                          cheap_birth=op=="mul" and dst<=4))
        mem[dst] = value

    if include_exit:
        src = list(map(int, lines[-1].split(",")))
        trace.append(dict(op="exit", dst=0, src=src, cells=[mem.get(a,0) for a in range(1,5)],
                          imports=[], reads=[mem[a] for a in src if a<=4], birth=0,
                          cheap_birth=False))
    return trace

def probe(path, include_exit=False):
    trace = load_trace(path, include_exit)
    stats = {key: [(0, []) for _ in range(len(trace)+1)]
             for key in ("linear", "joint", "linear_relative", "joint_relative", "joint_live", "joint_live_births")}
    crossing = []
    for lo in range(len(trace)):
        imports, reads, linear, births = [], [], [], []
        cells = trace[lo]["cells"]
        live, written = set(), set()
        pending, useful_births = {}, []
        for end in range(lo+1, len(trace)+1):
            row = trace[end-1]
            live.update(a for a in row["src"] if a <= 4 and a not in written)
            written.add(row["dst"])
            useful_births.extend(pending.pop(a) for a in row["src"] if a in pending)
            pending.pop(row["dst"], None)
            if row["cheap_birth"]:
                pending[row["dst"]] = row["birth"]
            imports.extend(row["imports"])
            reads.extend(row["reads"])
            births.append(row["birth"])
            if row["op"] == "mul":
                linear.extend(row["reads"])
            base = basis_of(births)
            known = basis_of([*births, *cells])
            assert len(basis_of([*known.values(), *imports, *reads])) == len(basis_of([*known.values(), *imports]))
            joint = len(basis_of([*base.values(), *reads])) - len(base)
            lin = len(basis_of(linear))
            live_birth_rank = len(basis_of([*useful_births,*reads])) - len(basis_of(useful_births))
            bounds = dict(joint=max(0,joint-4), linear=max(0,lin-4),
                          joint_live=max(0,joint-len(live)),
                          joint_live_births=max(0,live_birth_rank-len(live)),
                          joint_relative=len(basis_of([*known.values(),*reads]))-len(known),
                          linear_relative=len(basis_of([*linear,*(v & (2**32-1) for v in cells)]))
                                          -len(basis_of(v & (2**32-1) for v in cells)))
            for key,bound in bounds.items():
                assert bound <= len(imports)
                table = stats[key]
                if table[end][0] < table[end-1][0]:
                    table[end] = table[end-1]
                if bound and table[end][0] < table[lo][0]+bound:
                    table[end] = (table[lo][0]+bound, [*table[lo][1], [lo,end,bound,len(imports)]])
            if joint >= 5 and lin <= 4:
                crossing.append([lo,end,joint,lin,len(imports)])
    return dict(trace_len=len(trace), imports=sum(len(r["imports"]) for r in trace),
                optima={k:v[-1] for k,v in stats.items()},
                new_five_windows=len(crossing),
                shortest_new_five=min(crossing,key=lambda r:r[1]-r[0],default=None))

if __name__ == "__main__":
    result = probe(Path(sys.argv[1] if len(sys.argv)>1 else "candidate/best_4x4.ir"), "--exit" in sys.argv[2:])
    print(json.dumps(result, indent=2))
