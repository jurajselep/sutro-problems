"""Enumerate signed reductions through each tile output's live cut."""
from tile import *
from search import parse_ir_to_ssa
from collections import Counter
from functools import lru_cache
import time

@lru_cache(None)
def trees(leaves):
    if len(leaves)==1:
        return leaves
    shapes=[]
    for size in range(1,len(leaves)):
        for tail in it.combinations(leaves[1:],size-1):
            left=(leaves[0],*tail)
            right=tuple(v for v in leaves if v not in left)
            shapes.extend(it.product(trees(left),trees(right)))
    return tuple(shapes)

def partition(prog,root):
    consumers=Counter(s for o in prog.ops for s in o.srcs)
    definitions={o.dest:o for o in prog.ops}
    removed=[]
    terms=[]
    def walk(v,sign):
        op=definitions[v]
        if op.code not in ('add','sub') or (v != root and consumers[v] != 1):
            terms.append((v,sign))
            return
        removed.append(v)
        walk(op.srcs[0],sign)
        walk(op.srcs[1],-sign if op.code=='sub' else sign)
    walk(root,1)
    return removed,tuple(terms)

def recast(prog, tree, root, removed, delays):
    old=[op for op in prog.ops if op.dest not in removed]
    fresh=max(op.dest for op in prog.ops)+1
    new={}
    def build(node, dest=None):
        nonlocal fresh
        if isinstance(node[0],int):
            return node
        a,sa=build(node[0]); b,sb=build(node[1])
        if sa<sb:
            a,b,sa,sb=b,a,sb,sa
        if dest is None:
            dest=fresh
            fresh+=1
        new[dest]=SSAOp('add' if sa==sb else 'sub',dest,(a,b))
        return dest,sa
    assert build(tree,root)[1]==1
    birth={o.dest:i+1 for i,o in enumerate(old)}
    insertions={}
    old_root=next(i for i,op in enumerate(prog.ops) if op.dest==root)
    anchor=sum(op.dest not in removed for op in prog.ops[:old_root])
    for (dest,op),delay in zip(new.items(),delays):
        earliest=max(birth[s] for s in op.srcs)
        cut=max(earliest, min(len(old), anchor if delay is None else earliest+delay))
        birth[dest]=cut
        insertions.setdefault(cut,[]).append(op)
    ops=[]
    for i in range(len(old)+1):
        ops.extend(insertions.get(i,[]))
        if i<len(old):
            ops.append(old[i])
    return SSAProgram(ops,prog.outputs)

def run(tile_idx,path,seed,seconds):
    begin=time.monotonic()
    prog,_=parse_ir_to_ssa(Path(path).read_text())
    incumbent=verify_and_score_ir(Path(path).read_text())
    rng=random.Random(seed)
    best=incumbent
    tested=set()
    stats=Counter()
    roots=[prog.outputs[sem[id][1]] for id in tiles[tile_idx][3]]
    print('frontiers',[(r,partition(prog,r)) for r in roots],flush=True)

    def evaluate(candidate,root,detail):
        nonlocal best,prog
        q=canonicalize_ssa(candidate)
        key=tuple(q.ops),q.outputs
        if key in tested:
            return False
        tested.add(key)
        stats['examined']+=1
        ir,cost,exact=measure(q,cutoff=best,limit=.45)
        if ir and cost<best:
            best,prog=cost,candidate
            stats['improved']+=1
            Path(f'work/fold{seed}.ir').write_text(ir)
            print('best',best,exact,root,detail,dict(stats),flush=True)
            return True
        return False

    for sweep in range(3):
        won=False
        for root in roots:
            current=prog
            removed,terms=partition(current,root)
            order=list(trees(terms))
            rng.shuffle(order)
            for tree in order:
                for delay in ((0,)*len(removed),(None,)*len(removed),
                              tuple(rng.choice([0,1,3,5,9,None]) for _ in removed)):
                    if time.monotonic()-begin>=seconds:
                        print('done',best,incumbent,dict(stats),flush=True)
                        return
                    if evaluate(recast(current,tree,root,removed,delay),root,(tree,delay)):
                        won=True
        if not won:
            break
    print('done',best,incumbent,dict(stats),flush=True)

if __name__=='__main__':
    run(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]),float(sys.argv[4]))
