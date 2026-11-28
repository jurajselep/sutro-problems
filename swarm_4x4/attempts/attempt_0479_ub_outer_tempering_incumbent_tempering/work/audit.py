"""Check semantic trace and copy reader topology independently of addresses."""
from collections import Counter, defaultdict
from pathlib import Path
import sys

from adjoint479 import WORK, decompile_semantics, parse_ir_to_ssa, solve_tier_exact, verify_and_score_ir
from exact_alloc import addr_cost, emit_ir_from_ssa


def signature(program):
    tags = decompile_semantics(program)
    edges = defaultdict(list)
    math = []
    for op in program.ops:
        if op.code == "copy":
            edges[op.srcs[0]].append(("copy",op.dest))
        else:
            math.append((op.code,tags[op.dest]))
        if op.code == "mul":
            for src in op.srcs:
                edges[src].append(("mul",tags[op.dest]))

    def tree(v):
        return tuple(sorted((kind, tree(w) if kind=="copy" else w) for kind,w in edges[v]))

    return tuple(math), tuple(tree(u) for u in range(32))


def audit(path):
    text = Path(path).read_text()
    pg,addresses = parse_ir_to_ssa(text)
    base = parse_ir_to_ssa((WORK/"control.ir").read_text())[0]
    old, old_routes = signature(base)
    math,routes = signature(pg)
    different = [u for u in range(32) if old_routes[u] != routes[u]]
    changed_opcodes = sum(a[0]!=b[0] for a,b in zip(old,math))
    changed_semantics = sum(a!=b for a,b in zip(old,math))
    _,cost7,optimal7 = solve_tier_exact(pg,time_limit=5,max_tier=7)
    _,cost8,optimal8 = solve_tier_exact(pg,time_limit=5,max_tier=8)
    cost = Counter()
    for op in pg.ops:
        cost[op.code] += sum(addr_cost(addresses[u]) for u in op.srcs)
    cost['exit'] = sum(addr_cost(addresses[u]) for u in pg.outputs)
    assert sum(cost.values()) == verify_and_score_ir(text)
    print(path, "score",sum(cost.values()),"costs",dict(cost),"optimal",
          (cost7,optimal7),(cost8,optimal8),
          "opcodes",changed_opcodes,"semantic",changed_semantics,"owners",different)
    for u in different:
        print(u,old_routes[u],routes[u])


def recolor(pool, output):
    original = parse_ir_to_ssa((WORK/"control.ir").read_text())[0]
    sig = signature(original)
    seen = set()
    best = 668
    for rec in Path(pool).read_text().split("END\n"):
        if not rec.strip():
            continue
        text = rec.split('\n',1)[1]
        pg,_ = parse_ir_to_ssa(text)
        key = tuple(pg.ops)
        if key in seen:
            continue
        math, routes = signature(pg)
        if math == sig[0] or routes == sig[1]:
            continue
        seen.add(key)
        assign,cost,exact = solve_tier_exact(pg,cutoff=best,time_limit=.8)
        if assign:
            res = emit_ir_from_ssa(pg,assign)
            assert verify_and_score_ir(res) == cost
            Path(output).write_text(res)
            best = cost
            print('recolor',cost,exact,flush=True)
    print('checked',len(seen),'best',best,flush=True)


if __name__ == "__main__":
    if sys.argv[1] == 'recolor':
        recolor(*sys.argv[2:])
    else:
        for case in sys.argv[1:]:
            audit(case)
