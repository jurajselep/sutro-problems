"""Cyclic transpose of the Winograd trilinear circuit.

Move the original output reduction to an operand and transpose its former
operand circuit into the output reduction. Keep all seven multiplications.
"""
import itertools as it
import random
from collections import defaultdict
from probe import *
from search import SSAOp, gadget, verify_and_score_ir

def rotated(tile, flips, direction, alt):
    rows, inner, cols, original_roots = tile
    rows, inner, cols = [xs[::-1] if f else xs for xs,f in zip((rows,inner,cols),flips)]
    as_ = [4*i+k for i,k in it.product(rows,inner)]
    bs = [16+4*k+j for k,j in it.product(inner,cols)]
    roots = dict(zip(it.product(tile[0],tile[2]),original_roots))
    cs = [roots[i,j] for i,j in it.product(rows,cols)]
    original = gadget(tile,flips,'winograd_alt' if alt else 'winograd')
    muls = [op for op in original if op.code=='mul']
    before = original[:original.index(muls[0])]
    after = original[original.index(muls[-1])+1:]
    fresh = 32+len(base.ops)
    ops = []
    def put(code, srcs, dest=None):
        nonlocal fresh
        if dest is None:
            dest = fresh
            fresh += 1
        ops.append(SSAOp(code,dest,tuple(srcs)))
        return dest

    def reverse(graph, seeds, leaves, order):
        accum = defaultdict(list)
        for value, seed in seeds.items():
            accum[value].append(seed)
        def collapse(terms, dest=None):
            if order:
                terms = terms[::-1]
            terms = sorted(terms,key=lambda term:-term[1])
            a, sign = terms[0]
            for index,(b, other) in enumerate(terms[1:],1):
                tail = dest if index == len(terms)-1 else None
                a = put('add' if sign==other else 'sub',(a,b),tail)
            return a, sign
        for op in reversed(graph):
            if accum[op.dest]:
                out, sign = collapse(accum[op.dest])
                a,b = op.srcs
                accum[a].append((out,sign))
                accum[b].append((out,sign if op.code=='add' else -sign))
        return {v:collapse(accum[v],dest) for v,dest in leaves.items()}

    # Index lists are in row-major order. trace(ABD) is cyclic, so the old
    # output coordinates are transposed into the new operand coordinates.
    transpose = [0,2,1,3]
    if direction == 0:
        surviving, differentiated = as_, bs
        operand, new_inputs = bs, [as_[i] for i in transpose]
        result = dict(zip(bs,[cs[i] for i in transpose]))
        surviving_index = 0
    else:
        surviving, differentiated = bs, as_
        operand, new_inputs = as_, [bs[i] for i in transpose]
        result = dict(zip(as_,[cs[i] for i in transpose]))
        surviving_index = 1
    primal = dict(zip(surviving,operand))
    adjoint_graph = []
    diff = set(differentiated)
    for op in before:
        if op.srcs[0] in diff:
            assert op.srcs[1] in diff
            diff.add(op.dest)
            adjoint_graph.append(op)
        else:
            primal[op.dest] = put(op.code,(primal[s] for s in op.srcs))
    adjoint_inputs = reverse(after,dict(zip(cs,[(v,1) for v in new_inputs])),
                             dict.fromkeys(op.dest for op in muls),alt)
    product_seeds = {}
    for op in muls:
        v, sign = adjoint_inputs[op.dest]
        m = put('mul',(primal[op.srcs[surviving_index]],v))
        product_seeds.setdefault(op.srcs[1-surviving_index],[]).append((m,sign))
    assert all(len(x)==1 for x in product_seeds.values())
    final = reverse(adjoint_graph,{v:x[0] for v,x in product_seeds.items()},result,alt)
    assert all(final[v]==(result[v],1) for v in result), final
    return ops

def run():
    rng=random.Random(253)
    best=10**9
    tested=0
    for tile_id,tile in enumerate(tiles):
        old,_,_ = prepare(tile,(0,0,0),'winograd')
        captures=defaultdict(list)
        owners=dict(enumerate(range(32)))
        for op in old:
            if op.code=='copy' and op.srcs[0] in owners:
                owners[op.dest]=owners[op.srcs[0]]
                captures[owners[op.dest]].append(op.dest+.05)
        for flips,direction,alt in it.product(it.product((0,1),repeat=3),(0,1),(False,True)):
            new=rotated(tile,flips,direction,alt)
            default={v:float(v) for v in tile[3]}
            for op in reversed(new):
                for s in op.srcs:
                    default[s]=min(default.get(s,1e9),default[op.dest]-.1)
            for mode in range(5):
                offsets=([-8,0,8,0,0][mode])
                preferred=[]
                for op in new:
                    p=default[op.dest]+offsets
                    near=[c for s in op.srcs for c in captures[s] if abs(c-p)<=18]
                    if mode>=3 and near:
                        p=min(near,key=lambda x:abs(x-p)) if mode==3 else rng.choice(near)
                    preferred.append(p)
                ir,cost,exact=measure(schedule(old,new,preferred,{}),limit=.5)
                tested+=1
                print('trial',tile_id,flips,direction,alt,mode,cost,exact,flush=True)
                if ir and cost<best:
                    best=cost
                    Path('work/cyclic_best.ir').write_text(ir)
                    Path('work/cyclic_best.txt').write_text(f'{tile_id} {flips} {direction} {alt} {mode} {cost}\n')
    print('done',tested,best,flush=True)

if __name__=='__main__':
    run()
