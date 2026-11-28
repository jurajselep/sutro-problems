"""Pull back the paired output through the B leg and lower to SSA."""
from collections import defaultdict
from pathlib import Path
import argparse
import itertools
import random
import sys
import time

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parent.parent.glob("attempt_0097*/work"))))
from exact_alloc import (SSAOp, SSAProgram, canonicalize_ssa, emit_ir_from_ssa,
                         parse_ir_to_ssa, solve_tier_exact, verify_and_score_ir)


def extract(control):
    owner = dict(enumerate(range(32)))
    for op in control.ops:
        if op.code == "copy":
            owner[op.dest] = owner[op.srcs[0]]
    paired = dict(zip(control.outputs, range(16)))
    pullback = {}
    for op in reversed(control.ops):
        if op.dest not in paired:
            continue
        y = paired.pop(op.dest)
        if op.code in ("add", "copy"):
            for source in op.srcs:
                assert source not in paired
                paired[source] = y
            continue
        assert op.code == "mul"
        a, b = sorted(owner[s] for s in op.srcs)
        i, k = divmod(a, 4)
        i2, j = divmod(y, 4)
        assert i == i2 and b == 16 + 4*k + j
        # A^T is the first input and Y is the second input of the emitted program.
        pullback[k, i, j] = (4*k+i, 16+y, 4*k+j)
    assert not paired and len(pullback) == 64
    return pullback, owner


def reverse_probe(pullback):
    terms = list(pullback.values())
    uses = defaultdict(list)
    for index, (a,b,_) in enumerate(terms):
        for owner in (a,b):
            uses[owner].append(index)
    ops = []
    replicas = {}
    outputs = [None]*16

    def emit(code, *args):
        value = 32 + len(ops)
        ops.append(SSAOp(code, value, args))
        return value

    for index,(a,b,out) in enumerate(terms):
        for owner in (a,b):
            if index == uses[owner][-2]:
                replicas[owner] = emit("copy", owner)
        p = emit("mul", replicas.get(a,a), replicas.get(b,b))
        outputs[out] = p if outputs[out] is None else emit("add",outputs[out],p)
    return SSAProgram(ops, tuple(outputs))


def packet(control, pullback, owner):
    """Use packet coordinates to rank pullback terms and recover reader groups."""
    base_ops = []
    operand_uses = defaultdict(list)
    copy_cut = {}
    for op in control.ops:
        if op.code == "copy":
            copy_cut[op.dest] = len(base_ops)
            continue
        if op.code == "mul":
            a, b = sorted(op.srcs, key=owner.__getitem__)
            row, inner = divmod(owner[a], 4)
            _, col = divmod(owner[b]-16, 4)
            left, right, out = pullback[row,inner,col]
            assert out == 4*row+col
            base_ops.append(SSAOp("mul",op.dest,(left,right)))
            operand_uses[a].append((op.dest,0))
            operand_uses[b].append((op.dest,1))
        else:
            assert op.code == "add"
            base_ops.append(op)
    by_owner = defaultdict(list)
    for op in control.ops:
        if op.code == "copy":
            root = owner[op.dest]
            by_owner[root].append((op.dest,op.srcs[0],copy_cut[op.dest],
                                   tuple(operand_uses[op.dest])))
    return base_ops, operand_uses, dict(by_owner)


def lower(base, groups, outputs, routes, movement):
    ops = list(base)
    for uid, predecessor in movement:
        idx = next(i for i,op in enumerate(ops) if op.dest == uid)
        op = ops.pop(idx)
        slot = next(i+1 for i,p in enumerate(ops) if p.dest == predecessor)
        ops.insert(slot,op)
    cuts = defaultdict(list)
    position = {op.dest:i for i,op in enumerate(ops)}
    binding = {}
    for root, nodes in groups.items():
        if root in routes:
            nodes = routes[root]
        available = {}
        for uid, parent, nominal, leaves in nodes:
            deadline = min((position[d] for d,_ in leaves),default=len(ops))
            at = min(max(nominal,available.get(parent,0)), deadline)
            if at < available.get(parent,0):
                return None
            available[uid] = at
            cuts[at].append(SSAOp("copy",uid,(parent,)))
            binding.update({edge:uid for edge in leaves})
    result = []
    defined = set(range(32))
    for idx, op in enumerate(ops):
        for copy in cuts[idx]:
            if copy.srcs[0] not in defined:
                return None
            result.append(copy)
            defined.add(copy.dest)
        srcs = tuple(binding.get((op.dest,i),src) for i,src in enumerate(op.srcs))
        if any(src not in defined for src in srcs):
            return None
        result.append(SSAOp(op.code,op.dest,srcs))
        defined.add(op.dest)
    return canonicalize_ssa(SSAProgram(result,outputs))


def route_menu(root, nodes, uses, positions, next_uid):
    """Enumerate one new sibling or chained capture and one-leaf rebindings."""
    readers = sorted((edge for uid in [root]+[n[0] for n in nodes]
                      for edge in uses[uid]), key=lambda e:positions[e[0]])
    old_binding = {edge: uid for uid, _, _, leaves in nodes for edge in leaves}
    parents = [root]+[n[0] for n in nodes]
    if not nodes:
        return
    for edge in readers:
        old = old_binding.get(edge, root)
        for new in parents:
            if new == old:
                continue
            result = [(uid,p,t,tuple(e for e in leaves if e != edge)+(edge,) * (uid==new))
                      for uid,p,t,leaves in nodes]
            yield result
    for length in (1,2,3):
        for selected in itertools.combinations(readers,length):
            first = positions[selected[0][0]]
            for parent in parents:
                if any(uid == parent and date > first for uid,_,date,_ in nodes):
                    continue
                for lag in (0, 1, 3):
                    result = [(uid,p,t,tuple(e for e in leaves if e not in selected))
                              for uid,p,t,leaves in nodes]
                    yield result + [(next_uid,parent,max(0,first-lag),selected)]


def moves(base):
    user_cuts = defaultdict(list)
    pos = {op.dest:i for i,op in enumerate(base)}
    for i,op in enumerate(base):
        for src in op.srcs:
            user_cuts[src].append(i)
    for i,op in enumerate(base):
        if op.code != "add":
            continue
        first = max(pos[s] for s in op.srcs)
        last = min(user_cuts[op.dest],default=len(base))
        for j in range(max(first,i-7),min(last,i+8)):
            if j not in (i-1,i) and any(p.code=="mul" for p in base[min(i,j+1):max(i,j+1)]):
                yield op.dest,base[j].dest


def checkpoint(program, output, cutoff=None):
    assignment, score, optimal = solve_tier_exact(program,cutoff=cutoff, time_limit=.65)
    if assignment is None:
        return None
    ir = emit_ir_from_ssa(program,assignment)
    assert verify_and_score_ir(ir) == score
    tmp = output.with_suffix(".tmp")
    tmp.write_text(ir)
    tmp.replace(output)
    print("witness",score,"optimal",optimal,flush=True)
    return score


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("mode",choices=("first","packet"))
    parser.add_argument("seconds",type=int,nargs="?",default=60)
    opts=parser.parse_args()
    original,_=parse_ir_to_ssa((WORK/"control.ir").read_text())
    pullback,owner = extract(original)
    if opts.mode=="first":
        checkpoint(reverse_probe(pullback),WORK/"first.ir")
        return
    base,uses,groups = packet(original,pullback,owner)
    pos={o.dest:i for i,o in enumerate(base)}
    before = tuple(o.code for o in base)
    options={v:list(route_menu(v,g,uses,pos,200+v)) for v,g in groups.items()}
    options={v:g for v,g in options.items() if g}
    move_list=list(moves(base))
    rng=random.Random(416)
    rounds=0
    seen=set()
    end=time.monotonic()+opts.seconds
    best=900
    while time.monotonic()<end:
        move=rng.choice(move_list)
        near=[v for v in options if min(abs(t-pos[move[0]]) for _,_,t,_ in groups[v])<=12]
        if not near:
            continue
        v=rng.choice(near)
        choices={v:rng.choice(options[v])}
        if len(near)>1 and rng.random()<.4:
            w=rng.choice([x for x in near if x!=v])
            choices[w]=rng.choice(options[w])
        program=lower(base,groups,original.outputs,choices,(move,))
        if program is None or tuple(op.code for op in program.ops if op.code!="copy")==before:
            continue
        key=tuple(program.ops)
        if key in seen:
            continue
        seen.add(key)
        rounds+=1
        score=checkpoint(program,WORK/"packet.ir",best)
        if score is not None:
            best=score
            print("at",rounds,move,choices,flush=True)
    print("done",rounds,best,flush=True)


if __name__=="__main__":
    main()
