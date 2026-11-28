"""Combine adjointed panel orders and regenerate routes from their use footprints."""
from collections import defaultdict
from heapq import heappop, heappush
from itertools import product
from pathlib import Path
import random
import sys
import time

from adjoint import WORK, pullback
from exact_alloc import (
    SSAOp, SSAProgram, decompile_semantics, emit_ir_from_ssa,
    parse_ir_to_ssa, solve_tier_exact, verify_classical_ssa,
)
from matmul import score_4x4


def describe(program):
    semantics = decompile_semantics(program)
    panels = [[] for _ in range(4)]
    captures = [[] for _ in range(32)]
    reductions = [[] for _ in range(16)]
    values = {v: ("in", v) for v in range(32)}
    rank = 0
    for order, op in enumerate(program.ops):
        kind, row, col = semantics[op.dest]
        if op.code == "mul":
            cell, mask = row, col
            inner = mask.bit_length()-1
            panels[inner].append(cell)
            for source in op.srcs:
                key = values[source]
                if key[0] == "cp":
                    captures[key[1]][key[2]][3].append(cell)
            values[op.dest] = ("sum", cell, mask)
            rank += 1
        elif kind != "C":
            assert op.code == "copy"
            owner = row*4+col+(kind=="B")*16
            index = len(captures[owner])
            captures[owner].append((rank, order, values[op.srcs[0]], []))
            values[op.dest] = ("cp", owner, index)
        else:
            assert op.code == "add"
            values[op.dest] = ("sum", row, col)
            reductions[row].append((rank, order, col, tuple(values[v] for v in op.srcs)))
    return panels, captures, reductions


def build(leaves, descriptions, pan_select, red_select, delays, swap, fresh_routes=None):
    orders = [descriptions[src][0][i] for i,src in enumerate(pan_select)]
    sequence = [(inner, cell) for inner, cells in enumerate(orders) for cell in cells]
    if swap:
        left,right = swap
        sequence[left],sequence[right] = sequence[right],sequence[left]
    ranks = {term:i for i,term in enumerate(sequence)}
    nodes = {}
    routes = {}
    for owner in range(32):
        inner = owner%4 if owner<16 else (owner-16)//4
        source = pan_select[inner]
        if fresh_routes and owner in fresh_routes:
            groups = fresh_routes[owner]
            all_reads = [cell for panel,cell in sequence
                         if panel == inner and owner in leaves[panel,cell][:2]]
            assert len(all_reads) == 4
            previous = ("in",owner)
            for replica, (mask, lead, chain) in enumerate(groups):
                reads = [cell for i,cell in enumerate(all_reads) if mask & (1<<i)]
                key = ("cp",owner,replica)
                first = min(ranks[inner,cell] for cell in reads)
                nodes[key] = ("copy",(max(0,first-lead),-32+owner),
                              (previous if chain else ("in",owner),))
                previous = key
                for cell in reads:
                    routes[owner,cell] = key
            continue
        for replica, (rank, time_order, parent, reads) in enumerate(descriptions[source][1][owner]):
            key = ("cp",owner,replica)
            preferred = min([ranks[inner,cell] for cell in reads] + [rank])
            preferred = max(0, preferred+delays.get(key,0))
            nodes[key] = ("copy", (preferred, time_order), (parent,))
            for cell in reads:
                routes[owner,cell] = key
    for rank,(inner,cell) in enumerate(sequence):
        a,b,_ = leaves[inner,cell]
        nodes["sum",cell,1 << inner] = (
            "mul", (rank,10000),
            (routes.get((a,cell),("in",a)),routes.get((b,cell),("in",b))),
        )
    for cell,source in enumerate(red_select):
        for rank, time_order, mask, children in descriptions[source][2][cell]:
            key = ("sum",cell,mask)
            nodes[key] = ("add",(max(0,rank+delays.get(key,0)),time_order),children)

    # Stable topological repair makes each event wait for its actual producer
    # when a leaf moved across the boundary in the chosen adjoint order.
    users = defaultdict(list)
    indegree = {}
    heap = []
    for key, (_,priority,parents) in nodes.items():
        indegree[key] = 0
        for parent in parents:
            if parent[0] != "in":
                users[parent].append(key)
                indegree[key] += 1
        if not indegree[key]:
            heappush(heap,(priority,key))
    names = {("in",i):i for i in range(32)}
    ops = []
    while heap:
        _, key = heappop(heap)
        code, _, parents = nodes[key]
        dest = 32+len(ops)
        names[key] = dest
        ops.append(SSAOp(code,dest,tuple(names[parent] for parent in parents)))
        for user in users[key]:
            indegree[user] -= 1
            if not indegree[user]:
                heappush(heap,(nodes[user][1],user))
    assert len(ops)==len(nodes)
    return SSAProgram(ops,tuple(names["sum",i,15] for i in range(16)))


def run(seconds, paths):
    end = time.monotonic()+seconds
    rng = random.Random(288)
    controls = [parse_ir_to_ssa(p.read_text())[0] for p in paths]
    template = controls[0]
    reference_word = tuple(op.code for op in template.ops if op.code != "copy")
    leafmap = {(a%4,c):(a,b,c) for a,b,c in pullback(template)}
    descriptions = tuple(describe(trace) for trace in controls)
    n = len(controls)
    best = 10000
    seen, frontier = set(), []
    initial = iter(
        (panel, (r,)*16, (), swap)
        for panel in product(range(n),repeat=4) for r in range(n)
        for swap in (None, (15,16),(31,32),(47,48))
    )
    counts = defaultdict(int)
    attempts = 0
    while time.monotonic() < end:
        state = next(initial, None) if attempts < 5000 else None
        attempts += 1
        if state is None:
            config = list(rng.choice(frontier)[1])
            which = rng.randrange(4)
            if which < 2:
                selected = list(config[which])
                selected[rng.randrange(len(selected))] = rng.randrange(n)
                config[which] = tuple(selected)
            elif which == 2:
                moved = dict(config[2])
                if rng.randrange(2):
                    moved["cp",rng.randrange(32),rng.randrange(3)] = rng.choice((-2,-1,0,1,2))
                else:
                    moved["sum",rng.randrange(16),rng.randrange(3,16)] = rng.choice((-2,-1,0,1,2))
                config[2] = tuple(sorted((k,v) for k,v in moved.items() if v))
            else:
                cut = rng.choice((16,32,48))
                config[3] = rng.choice((None,(cut-1,cut),(cut-2,cut),(cut-1,cut+1)))
            state = tuple(config)
        if state in seen:
            continue
        seen.add(state)
        pans, reds, delays, swap = state
        trace = build(leafmap,descriptions,pans,reds,dict(delays),swap)
        if tuple(op.code for op in trace.ops if op.code != "copy") == reference_word:
            counts["same opcode"] += 1
            continue
        assert verify_classical_ssa(trace)
        assign, score, exact = solve_tier_exact(
            trace, cutoff=best+5 if best<10000 else None, max_tier=7, time_limit=.25)
        counts["scored"] += 1
        if assign is None:
            continue
        frontier.append((score,state))
        frontier.sort(key=lambda entry: entry[0])
        del frontier[32:]
        if score < best:
            ir = emit_ir_from_ssa(trace,assign)
            assert score_4x4(ir) == score
            (WORK/"splice_best.tmp").write_text(ir)
            (WORK/"splice_best.tmp").replace(WORK/"splice_best.ir")
            best = score
            print("best",best,exact,counts["scored"],state,flush=True)
    print("done",best,dict(counts),flush=True)


if __name__ == "__main__":
    run(float(sys.argv[1]),tuple(map(Path,sys.argv[2:])))
