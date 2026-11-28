"""Build an A-adjoint packet scaffold, then jointly change two boundary events."""
from collections import defaultdict
from pathlib import Path
import itertools
import random
import sys
import time

from adjoint import WORK, adjoint, SSAOp, SSAProgram, parse_ir_to_ssa, solve_tier_exact, emit_ir_from_ssa
from exact_alloc import canonicalize_ssa, decompile_semantics, verify_and_score_ir


def scaffold(original):
    """Rank adjoint leaves by the incumbent's packet coordinates.

    Copy placements here are reference cuts for the subsequent regeneration.
    """
    lookup = adjoint(original)
    vals = {i: i for i in range(32)}
    owners = {i: i for i in range(32)}
    ops = []
    for op in original.ops:
        dest = len(ops)+32
        if op.code == "mul":
            left, right = sorted(op.srcs, key=owners.__getitem__)
            i, old_inner = divmod(owners[left], 4)
            _, old_column = divmod(owners[right]-16, 4)
            a,b,out = lookup[i, old_inner, old_column]
            assert out == 4*i+old_column
            captures = {owners[src]: vals[src] for src in op.srcs}
            directions = (a,b) if op.srcs[0] == left else (b,a)
            sources = tuple(captures[owner] for owner in directions)
        else:
            sources = tuple(vals[s] for s in op.srcs)
        ops.append(SSAOp(op.code,dest,sources))
        vals[op.dest] = dest
        if op.code == "copy":
            owners[op.dest] = owners[op.srcs[0]]
    return SSAProgram(ops,tuple(vals[s] for s in original.outputs))


def signature(program):
    return tuple(op.code for op in program.ops if op.code != "copy")


def routes(program):
    semantic = decompile_semantics(program)
    readers = defaultdict(list)
    for op in program.ops:
        if op.code == "copy":
            readers[op.srcs[0]].append(("copy",op.dest))
        elif op.code == "mul":
            tag = semantic[op.dest]
            for src in op.srcs:
                readers[src].append(("mul",*tag[1:]))
    def visit(value):
        return tuple(sorted(("copy",visit(item[1])) if item[0]=="copy" else item
                            for item in readers[value]))
    return tuple(visit(i) for i in range(32))


def edits(program):
    defs = {op.dest: idx for idx,op in enumerate(program.ops)}
    consumers = defaultdict(list)
    for idx, op in enumerate(program.ops):
        for src in op.srcs:
            consumers[src].append(idx)
    origins = dict(enumerate(range(32)))
    replicas = [[i] for i in range(32)]
    semantic = decompile_semantics(program)
    moves = []
    choices = []
    for idx, op in enumerate(program.ops):
        if op.code == "add":
            earliest = max(defs[s] for s in op.srcs)+1
            latest = min(consumers.get(op.dest,[len(program.ops)]))
            for slot in range(max(earliest,idx-6),min(idx+7,latest+1)):
                if slot in (idx, idx+1):
                    continue
                crossed = program.ops[min(idx,slot):max(idx,slot)]
                if any(x.code=="mul" for x in crossed):
                    moves.append((idx,slot))
            continue
        for arg, src in enumerate(op.srcs):
            owner = origins[src]
            for replica in replicas[owner]:
                if replica != src:
                    choices.append((op.dest,arg,replica))
        if op.code == "copy":
            owner = origins[op.srcs[0]]
            origins[op.dest] = owner
            replicas[owner].append(op.dest)
    return moves, choices, defs, consumers, origins


def lower(program, move, redirects, relay):
    ops = list(program.ops)
    if move:
        old, cut = move
        op = ops.pop(old)
        ops.insert(cut-(cut>old), op)
    changes = {(dest,arg):src for dest,arg,src in redirects}
    if relay:
        parent, reader_ids = relay
        uid = max(x.dest for x in ops)+1
        slot = next(i for i,op in enumerate(ops) if op.dest == reader_ids[0][0])
        ops.insert(slot,SSAOp("copy",uid,(parent,)))
        changes.update({(dest,arg):uid for dest,arg in reader_ids})
    if changes:
        ops = [SSAOp(op.code,op.dest,tuple(changes.get((op.dest,i),src)
                     for i,src in enumerate(op.srcs))) for op in ops]
    needed = set(program.outputs)
    reduced = []
    for op in reversed(ops):
        if op.dest in needed:
            reduced.append(op)
            needed.update(op.srcs)
    return canonicalize_ssa(SSAProgram(list(reversed(reduced)),program.outputs))


def build_relays(program, consumers, origins):
    for src, readers in consumers.items():
        if src not in origins:
            continue
        leaves = [(program.ops[i].dest, program.ops[i].srcs.index(src))
                  for i in readers if program.ops[i].code == "mul"]
        for width in (1,2,3):
            for indices in itertools.combinations(range(len(leaves)),width):
                yield (src,tuple(leaves[i] for i in indices))


def search(text, output, seconds, controls, seed):
    start = time.monotonic()
    rng = random.Random(seed)
    original,_ = parse_ir_to_ssa(text)
    old = signature(controls), routes(controls)
    moves, choices, defs, consumers, origins = edits(original)
    relays = list(build_relays(original,consumers,origins))
    print("pool",len(moves),len(choices),len(relays),flush=True)
    close = [
        (move, (c,), None) for move in moves for c in choices
        if abs(move[0]-defs[c[0]]) <= 11
    ] + [
        (move, (), relay) for move in moves for relay in relays
        if abs(move[0]-defs[relay[1][0][0]]) <= 9
    ]
    rng.shuffle(close)
    steps = iter(close)
    best = 677
    checked = 0
    seen = set()
    while time.monotonic()-start < seconds:
        state = next(steps,None)
        if state is None:
            move = rng.choice(moves)
            redirects = tuple(rng.sample(choices,rng.choice((1,2,2,3))))
            state = move, redirects, (rng.choice(relays) if rng.randrange(3)==0 else None)
        if state in seen:
            continue
        seen.add(state)
        try:
            pg = lower(original,*state)
        except KeyError:
            continue
        if signature(pg)==old[0] or routes(pg)==old[1]:
            continue
        ass,score,exact = solve_tier_exact(pg,max_tier=7,cutoff=best-1,time_limit=.45)
        checked += 1
        if ass:
            ir = emit_ir_from_ssa(pg,ass)
            assert verify_and_score_ir(ir)==score
            best=score
            tmp = output.with_suffix(".tmp")
            tmp.write_text(ir)
            tmp.replace(output)
            print("best",checked,best,exact,state,flush=True)
    print("done",checked,best,flush=True)

if __name__ == "__main__":
    source = WORK/"incumbent.ir"
    control,_ = parse_ir_to_ssa(source.read_text())
    mode = sys.argv[1]
    if mode == "scaffold":
        _,addresses = parse_ir_to_ssa(source.read_text())
        text = emit_ir_from_ssa(scaffold(control),addresses)
    else:
        text = Path(mode).read_text()
    search(text, Path(sys.argv[2]),float(sys.argv[3]),control,353)
