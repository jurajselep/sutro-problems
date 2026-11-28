"""B-leg contraction adjoint, with semantic packet replay and fresh copy SSA."""
from collections import defaultdict
from pathlib import Path
import argparse
import itertools
import random
import sys
import time

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parent.parent.glob("attempt_0097*/work"))))
from exact_alloc import (
    SSAOp, SSAProgram, canonicalize_ssa, parse_ir_to_ssa, solve_tier_exact,
    emit_ir_from_ssa, verify_and_score_ir, rebuild_reduction_trees,
)


def adjoint_leaves(control):
    roots = dict(enumerate(range(32)))
    for op in control.ops:
        if op.code == "copy":
            roots[op.dest] = roots[op.srcs[0]]
    cotangent = {v: divmod(c, 4) for c, v in enumerate(control.outputs)}
    leaves = {}
    for op in reversed(control.ops):
        if op.dest not in cotangent:
            continue
        i, j = cotangent.pop(op.dest)
        if op.code == "add":
            for v in op.srcs:
                assert v not in cotangent
                cotangent[v] = (i, j)
        else:
            assert op.code == "mul"
            a, b = sorted(roots[v] for v in op.srcs)
            k, col = divmod(b - 16, 4)
            assert a == 4*i+k and col == j
            # <AB,Y> = <B,A^T Y>; emitted input matrices are X=A^T and Y.
            leaves[k, i, j] = (4*k+i, 16+4*i+j, 4*k+j)
    assert len(leaves) == 64 and not cotangent
    return leaves


def normalize(template, leaves):
    """Predict reader groups from a packet template in output-row coordinates."""
    owner = dict(enumerate(range(32)))
    copies = {}
    ops = []
    result_tags = {}
    product_inputs = {}
    for op in template.ops:
        if op.code == "copy":
            p, = op.srcs
            owner[op.dest] = owner[p]
            copies[op.dest] = (len(ops), p, owner[p])
            continue
        if op.code == "mul":
            a, b = sorted(owner[v] for v in op.srcs)
            row, inner = divmod(a, 4)
            col = (b-16) % 4
            u, v, c = leaves[row, inner, col]
            assert {u, v} == {owner[x] for x in op.srcs}
            result_tags[op.dest] = c
            # Retain the template's commutative operand orientation only.
            product_inputs[op.dest] = (u,v) if owner[op.srcs[0]] == u else (v,u)
        else:
            assert op.code == "add"
            a,b = (result_tags[x] for x in op.srcs)
            assert a == b
            result_tags[op.dest] = a
        ops.append(op)
    assert [result_tags[v] for v in template.outputs] == list(range(16))
    return ops, copies, owner, product_inputs


def reroute(template, leaves, owner_choice=None, split=None, shift=0, second=None):
    ops, copies, owner, product_inputs = normalize(template, leaves)
    insert = defaultdict(list)
    route = {}
    plan = {}
    owners = {} if owner_choice is None else {owner_choice: (split, shift)}
    if second is not None:
        u, cut, offset = second
        owners[u] = (cut, offset)
    next_id = 1000
    edges = defaultdict(list)
    for idx, op in enumerate(ops):
        if op.code == "mul":
            for side, src in enumerate(op.srcs):
                edges[owner[src]].append((idx, side))
                if owner[src] not in owners:
                    route[idx,side] = src
    for dest, (cut, parent, u) in copies.items():
        if u not in owners:
            insert[cut].append(SSAOp("copy", dest, (parent,)))
    for u, (groups, offset) in owners.items():
        assert len(edges[u]) == 4
        for j, (group, parent_group) in enumerate(groups):
            assert group
            selected = [edges[u][i] for i in group]
            group_offset = offset[j] if isinstance(offset,tuple) else offset
            slot = max(0, selected[0][0] + group_offset)
            parent, birth = plan.get((u,parent_group), (u,-1))
            slot = max(slot,birth)
            assert slot <= selected[0][0]
            insert[slot].append(SSAOp("copy", next_id, (parent,)))
            plan[u, group] = (next_id,slot)
            for edge in selected:
                route[edge] = next_id
            next_id += 1
    out = []
    for i, op in enumerate(ops):
        out.extend(insert[i])
        if op.code == "mul":
            sources = tuple(route.get((i,s),v) for s,v in enumerate(product_inputs[op.dest]))
            assert tuple(owner.get(x,v) for x,v in zip(sources,product_inputs[op.dest])) == product_inputs[op.dest]
            op = SSAOp("mul",op.dest,sources)
        out.append(op)
    return canonicalize_ssa(SSAProgram(out,template.outputs))


def patterns():
    yield ()
    for size in range(2,5):
        for group in itertools.combinations(range(4),size):
            yield ((group,None),)
            for n in range(1,size):
                yield ((group[:n],None),(group[n:],group[:n]))
                yield ((group[:n],None),(group[n:],None))


def fingerprint(program, leaves):
    ops, _, owners, _ = normalize(program, leaves)
    tags = {}
    signature = []
    for op in ops:
        tags[op.dest] = (tuple(sorted(owners[v] for v in op.srcs))
                         if op.code == "mul" else
                         tuple(sorted(itertools.chain.from_iterable(tags[v] for v in op.srcs))))
        signature.append((op.code,tags[op.dest]))
    return signature


def copy_signature(program):
    """Describe reader sets and nested relays without SSA numbers."""
    users = defaultdict(list)
    for op in program.ops:
        for side, src in enumerate(op.srcs):
            users[src].append((op, side))
    owners = dict(enumerate(range(32)))
    for op in program.ops:
        if op.code == "copy":
            owners[op.dest] = owners[op.srcs[0]]

    def children(v):
        result = []
        for op, side in users[v]:
            if op.code == "copy":
                result.append(("copy", children(op.dest)))
            else:
                assert op.code == "mul"
                result.append(("mul", owners[op.srcs[1-side]]))
        return tuple(sorted(result))

    return tuple(children(u) for u in range(32))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("first","sweep","paired","reroute"))
    parser.add_argument("--reference", type=Path, default=WORK/"incumbent.ir")
    parser.add_argument("--output", type=Path, default=WORK/"probe.ir")
    parser.add_argument("--seconds", type=float, default=90)
    parser.add_argument("--cap", type=int, default=900)
    parser.add_argument("--seed", type=int, default=543)
    args = parser.parse_args()
    control,_ = parse_ir_to_ssa((WORK/"incumbent.ir").read_text())
    template,_ = parse_ir_to_ssa(args.reference.read_text())
    leaves = adjoint_leaves(control)
    control_fp = fingerprint(control,leaves)
    control_codes = [op for op,_ in control_fp]
    best = args.cap + 1
    deadline = time.monotonic()+args.seconds
    rng = random.Random(args.seed)
    control_routes = copy_signature(control)
    group_options = tuple(patterns())
    seen = set()
    rotation_options = [(c,t,d) for c in range(16) for t in range(15)
                        for d in ((0,0,0),(0,1,0),(1,0,0),(0,0,1),(0,2,0))]
    rng.shuffle(rotation_options)
    n_valid = n_exact = 0
    if args.mode == "first":
        # Latest capture of a complete reader group and an independently rotated tree.
        trials = ((0, ((tuple(range(4)),None),), 0, ((0,t,d),), None)
                  for t in range(15) for d in ((0,0,0),(0,1,0)))
    else:
        def generate():
            if args.mode in ("sweep","reroute"):
                for c,t,d in rotation_options if args.mode == "sweep" else ():
                    yield None,None,0,((c,t,d),),None
                candidates = [(u,g,s) for u in range(32) for g in group_options
                              for s in (0,-1,-2,-4)]
                rng.shuffle(candidates)
                for u,g,s in candidates:
                    yield u,g,s,(),None
            while True:
                u,v = rng.sample(range(32),2)
                c,t,d = rng.choice(rotation_options)
                e,h,f = rng.choice(rotation_options)
                g = rng.choice(group_options)
                second = (v,rng.choice(group_options),rng.choice((0,-1,-3)))
                if args.mode == "sweep":
                    second = None
                yield u,g,rng.choice((0,-1,-3)),((c,t,d),(e,h,f)),second
        trials = generate()
    for u,groups,shift,trees,second in trials:
        if time.monotonic() >= deadline:
            break
        program = reroute(template,leaves,u,groups,shift,second)
        program = rebuild_reduction_trees(program,{c:(t,*d) for c,t,d in trees})
        fp = fingerprint(program,leaves)
        if [op for op,_ in fp] == control_codes:
            continue
        if args.mode != "sweep" and copy_signature(program) == control_routes:
            continue
        key = (tuple(program.ops), program.outputs)
        if key in seen:
            continue
        seen.add(key)
        n_valid += 1
        alloc,score,exact = solve_tier_exact(program,cutoff=best,time_limit=.45)
        n_exact += exact
        if alloc is None:
            continue
        ir = emit_ir_from_ssa(program,alloc)
        assert verify_and_score_ir(ir) == score
        args.output.write_text(ir)
        best = score
        print("witness",n_valid,score,exact,u,groups,shift,trees,second,flush=True)
    print("done",n_valid,n_exact,best,flush=True)


if __name__ == "__main__":
    main()
