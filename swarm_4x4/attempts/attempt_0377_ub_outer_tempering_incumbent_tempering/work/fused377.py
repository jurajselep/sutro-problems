"""Reassociate a tile decoder with an incumbent exterior contribution."""
import sys
from pathlib import Path
sys.path.insert(0, str(next(Path('..').glob('attempt_0084*/work')).resolve()))
from search import *

def fuse(tile, flips, kind, choices):
    old,new,p = prepare(tile,flips,kind)
    priorities = dict(zip((o.dest for o in new), p))
    for target, choice in zip(tile[3],choices):
        if not choice:
            continue
        definition = next(o for o in new if o.dest == target)
        consumers = [o for o in old if target in o.srcs]
        assert len(consumers) == 1 and consumers[0].code == 'add'
        parent = consumers[0]
        ext = next(s for s in parent.srcs if s != target)
        a,b = definition.srcs
        if choice == 1:
            early = SSAOp('add',target,(ext,b)) if definition.code == 'add' else SSAOp('sub',target,(ext,b))
            final = SSAOp('add',parent.dest,(a,target))
        else:
            early = SSAOp('add',target,(ext,a))
            final = SSAOp(definition.code,parent.dest,(target,b))
        old.remove(parent)
        new[new.index(definition)] = early
        new.append(final)
        priorities[parent.dest] = parent.dest
        priorities[target] = max(priorities[target], ext + .01)
    return old, new, [priorities[o.dest] for o in new]

def save(ir, cost, tile, choices):
    Path('candidate/best_4x4.ir').write_text(ir)
    Path('work/REPORT.md').write_text(f'''RESULT       First full one-tile probe scored {cost} versus 665, a net increase of {cost-665} weighted reads, with 63 multiplications.
CHANGE       Replace the closed tile {tile[:3]} (rows, inner indices, columns, zero based) with Strassen–Winograd. Reassociate the tile decoder with the first exterior contribution using choices {choices}, so the decoder can consume an exterior value before the original tile sum exists.
CHECKS       Exact fixed-trace tier allocation and local symbolic scoring agree at {cost}. Counts and read costs are {breakdown(ir)}.
DID NOT WORK The first fused schedule scored {cost}, above 665.
RISKS        The exact coloring result applies to this order and replica routing. Independent and Lean verification are pending.
NEXT LEVER   Move the fused additions across the staging cuts while retaining the exterior multiplication order.
''')

if __name__ == '__main__':
    tile = tiles[0]
    choices = (0,0,1,0)
    old,new,p = fuse(tile,(0,0,0),'winograd',choices)
    # The two old sources include an exterior SSA value already defined in old.
    ir,cost,exact = measure(schedule(old,new,p,{}),limit=8)
    assert ir and exact
    save(ir,cost,tile,choices)
    Path('work/first.ir').write_text(ir)
    print(cost,tile,breakdown(ir),flush=True)
