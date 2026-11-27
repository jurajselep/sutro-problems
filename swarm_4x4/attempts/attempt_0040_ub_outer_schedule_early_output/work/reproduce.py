"""Rebuild and exactly recolor the 667 outer witness from attempt 0029."""
from early import BASE,W,ea
from pull import pulls

def recolor(pg, name):
    pg=ea.canonicalize_ssa(pg)
    assignment,cost,exact=ea.solve_tier_exact(pg,max_tier=7,time_limit=30)
    ir=ea.emit_ir_from_ssa(pg,assignment) if assignment else None
    assert ir and exact, (name,cost)
    print(f'{name}: {cost}')
    return ea.parse_ir_to_ssa(ir)[0], ir

def main():
    pg,_=recolor(ea.rebuild_reduction_trees(BASE,{0:(2,0,4,0)}),'C00 tree')
    for desc,new,_ in pulls(pg,None,44,8,2):
        if desc == dict(output=4,old=137,new=135,pulled=[136,137]):
            pg = new
            break
    else:
        raise AssertionError('missing C10 reduction tail')
    for first,size,target in [(128,3,131),(134,2,136)]:
        i,j=first-1,target-1
        block=pg.ops[i:i+size]
        rest=pg.ops[:i]+pg.ops[i+size:]
        pg=ea.SSAProgram(rest[:j]+block+rest[j:],pg.outputs)
    pg, _=recolor(pg,'finalization block moves')
    _,ir=recolor(ea.rebuild_reduction_trees(pg,{10:(9,0,0,0)}),'C22 tree')
    out=W/'reproduced_667.ir'
    out.write_text(ir)
    assert ea.verify_and_score_ir(ir)==667

if __name__=='__main__':
    main()
