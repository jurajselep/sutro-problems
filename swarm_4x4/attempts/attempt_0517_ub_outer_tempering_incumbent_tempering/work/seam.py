"""Exact two-cut packet moves with optional relay bypass and per-tier capacity."""
import argparse
from collections import defaultdict
from pathlib import Path
import sys

from ortools.sat.python import cp_model

from score import score_4x4
swarm = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(next((swarm / "attempts").glob("attempt_0097*")) / "work"))
from exact_alloc import (addr_cost, canonicalize_ssa, color_tiers_fast, decompile_semantics,
                         emit_ir_from_ssa, extract_liveness_and_cliques, parse_ir_to_ssa,
                         SSAOp, SSAProgram)


def solve(ir, args):
    program, addresses = parse_ir_to_ssa(ir)
    semantics = decompile_semantics(program)
    n = len(program.ops)
    cp = cp_model.CpModel()
    # Each window independently permutes its original slots. The intervening
    # instruction sequence is pinned. Selected replica chains can bridge them.
    position = {v: 0 for v in range(32)}
    all_slots = sorted(i+1 for a,b in args.window for i in range(a,b))
    mobile = set(args.mobile)
    assert mobile <= {i-1 for i in all_slots}
    eligible = {32+i for begin, end in args.window for i in range(begin,end)}
    for op in program.ops:
        v = op.dest
        i = v-32
        window = next(((a,b) for a,b in args.window if a <= i < b), None)
        if window is None:
            position[v] = i+1
        else:
            a,b = window
            domain = all_slots if i in mobile else range(a+1,b+1)
            position[v] = cp.new_int_var_from_domain(cp_model.Domain.from_values(domain),f"position_{v}")
            cp.add_hint(position[v],i+1)
    cp.add_all_different([position[i+31] for i in all_slots])

    # Optional captures retain their potential write slot when bypassed.
    # Removing a no-op slot does not change interference between actual values.
    copies = {op.dest for op in program.ops if op.code == "copy"}
    selected_roots = {semantics[v] for v in args.root}
    candidates = defaultdict(list)
    for v, tag in semantics.items():
        if v < 32 or v in copies:
            candidates[tag].append(v)
    optional = {v: cp.new_bool_var(f"keep_{v}") for v in copies
                if semantics[v] in selected_roots}
    for flag in optional.values():
        cp.add_hint(flag,1)
    reads = defaultdict(list)
    sources = {}
    def connect(src, dst, condition=None):
        a = position[src]
        b = position[dst]
        if isinstance(a,int) and isinstance(b,int):
            if a >= b:
                if condition is None:
                    raise ValueError((src,dst))
                cp.add(condition == 0)
                return
        else:
            ordered = cp.add(a < b)
            if condition is not None:
                ordered.only_enforce_if(condition)
        reads[src].append((b,condition))
        if src in optional:
            assert condition is not None
            cp.add_implication(condition,optional[src])

    for op in program.ops:
        v = op.dest
        for j, src in enumerate(op.srcs):
            tag = semantics[src]
            if tag not in selected_roots:
                assert v not in optional
                connect(src,v)
                sources[v,j] = src
                continue
            choices = {}
            for w in candidates[tag]:
                if w == v:
                    continue
                flag = cp.new_bool_var(f"bind_{w}_{v}_{j}")
                choices[w] = flag
                cp.add_hint(flag,int(w==src))
                connect(w,v,flag)
            cp.add(sum(choices.values()) == optional.get(v,1))
            sources[v,j] = choices
    for v in program.outputs:
        reads[v].append((n+1,None))

    old_reads = defaultdict(list)
    for op in program.ops:
        for s in op.srcs:
            old_reads[s].append(op.dest-31)
    for v in program.outputs:
        old_reads[v].append(n+1)
    tier_intervals = defaultdict(list)
    charge = []
    flags_for = {}
    tier_changes = []
    for v, birth in position.items():
        endpoints = [birth]
        variable_reads = []
        fixed = 0
        for endpoint, lit in reads[v]:
            if lit is not None:
                shadow = cp.new_int_var(0,n+1,f"endpoint_{v}_{len(endpoints)}")
                cp.add(shadow == endpoint).only_enforce_if(lit)
                cp.add(shadow == 0).only_enforce_if(~lit)
                endpoints.append(shadow)
                variable_reads.append(lit)
            else:
                fixed += 1
                endpoints.append(endpoint)
        if v in optional:
            assert fixed == 0
            cp.add(sum(variable_reads) >= optional[v])
        if all(isinstance(x,int) for x in endpoints):
            death = max(endpoints)
            span = death-birth
        else:
            death = cp.new_int_var(0,n+1,f"end_{v}")
            cp.add_max_equality(death,endpoints)
            span = cp.new_int_var(0,n+1,f"span_{v}")
            cp.add(span == death-birth)
        old_tier = addr_cost(addresses[v])
        can_change = not args.pin or v in eligible or semantics[v] in selected_roots
        if not can_change:
            can_change = any(any(a+1 <= u <= b for a,b in args.window) for u in old_reads[v])
        tier_radius = getattr(args,"tier_radius",7)
        tiers = range(max(1,old_tier-tier_radius),min(8,old_tier+tier_radius)+1) if can_change else (old_tier,)
        flags = {}
        for t in tiers:
            lit = cp.new_bool_var(f"tier_{v}_{t}")
            flags[t] = lit
            if t != old_tier:
                tier_changes.append(lit)
            cp.add_hint(lit,int(t==old_tier))
            tier_intervals[t].append(cp.new_optional_interval_var(birth,span,death,lit,f"live_{v}_{t}"))
            if fixed:
                charge.append(t*fixed*lit)
            for read in variable_reads:
                both = cp.new_bool_var(f"charged_{v}_{t}_{len(charge)}")
                cp.add(both <= lit)
                cp.add(both <= read)
                cp.add(both >= lit+read-1)
                charge.append(t*both)
        cp.add(sum(flags.values()) == optional.get(v,1))
        flags_for[v] = flags
    for tier, intervals in tier_intervals.items():
        cp.add_cumulative(intervals,[1]*len(intervals),2*tier-1)
    cp.add(sum(charge)<=args.cap)
    if getattr(args,"tier_budget",None) is not None:
        cp.add(sum(tier_changes)<=args.tier_budget)
    if args.invert:
        a,b=args.invert
        assert a < b
        cp.add(position[32+a] > position[32+b])
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.max_time_in_seconds = args.time
    solver.parameters.random_seed = 517
    status = solver.solve(cp)
    print("status", solver.status_name(status), "wall", round(solver.wall_time,3),
          "branches", solver.num_branches, flush=True)
    if status not in (cp_model.FEASIBLE,cp_model.OPTIMAL):
        return None
    kept = []
    tier = {v: next(t for t,l in flags.items() if solver.value(l))
            for v,flags in flags_for.items() if v not in optional or solver.value(optional[v])}
    for op in sorted(program.ops,key=lambda o:solver.value(position[o.dest])):
        v = op.dest
        if v not in tier:
            continue
        chosen = []
        for j in range(len(op.srcs)):
            src = sources[v,j]
            if isinstance(src,dict):
                src = next(s for s,l in src.items() if solver.value(l))
            chosen.append(src)
        kept.append(SSAOp(op.code,v,tuple(chosen)))
    remap = {v:v for v in range(32)} | {o.dest:32+i for i,o in enumerate(kept)}
    new_prog = canonicalize_ssa(SSAProgram(kept,program.outputs))
    assert len(new_prog.ops) == len(kept)
    alloc = [0]*len(remap)
    for v,i in remap.items():
        alloc[i] = tier[v]
    _, birth, death, nreads, *_ = extract_liveness_and_cliques(new_prog)
    mapping = color_tiers_fast(len(remap),birth,death,nreads,alloc)
    result = emit_ir_from_ssa(new_prog,mapping)
    score = score_4x4(result)
    assert score <= args.cap
    print("score",score,"removed_copies",len(program.ops)-len(kept),flush=True)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("ir",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--window",nargs=2,type=int,action="append",required=True)
    parser.add_argument("--root",type=int,nargs="+",required=True)
    parser.add_argument("--mobile",type=int,nargs="*",default=[])
    parser.add_argument("--invert",type=int,nargs=2)
    parser.add_argument("--time",type=float,default=12)
    parser.add_argument("--cap",type=int,default=664)
    parser.add_argument("--pin",action="store_true")
    parser.add_argument("--tier-radius",type=int,default=7)
    parser.add_argument("--tier-budget",type=int)
    args = parser.parse_args()
    ir = solve(args.ir.read_text(),args)
    if ir is not None:
        args.output.write_text(ir)


if __name__ == "__main__":
    main()
