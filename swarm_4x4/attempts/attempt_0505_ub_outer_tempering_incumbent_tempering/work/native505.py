"""Translate the staged tile DAG for dependent-pair native moves."""
from packets505 import *

def export(src,out,tile):
    prog,addresses=parse_ir_to_ssa(Path(src).read_text())
    hot=tile_region(prog,tiles[int(tile)])
    with Path(out).open('w') as f:
        print(len(prog.ops),len(prog.outputs),file=f)
        for o in prog.ops:
            print(o.srcs[0],o.srcs[1] if len(o.srcs)==2 else -1,file=f)
        print(*prog.outputs,file=f)
        print(*(addr_cost(addresses[v]) for v in range(32+len(prog.ops))),file=f)
        print(*(int(o.dest in hot) for o in prog.ops),file=f)

def recover(src,witness,out):
    raw=Path(src).read_text()
    prog,_=parse_ir_to_ssa(raw)
    rows=Path(witness).read_text().splitlines()
    best=verify_and_score_ir(raw)
    for i in range(0,len(rows)-2,3):
        objective,iter_no=map(int,rows[i].split())
        order=list(map(int,rows[i+1].split()))
        tiers=list(map(int,rows[i+2].split()))
        reordered=canonicalize_ssa(SSAProgram([prog.ops[v-32] for v in order],prog.outputs))
        n,birth,end,reads,_,_=extract_liveness_and_cliques(reordered)
        physical=color_tiers_fast(n,birth,end,reads,[tiers[v] for v in list(range(32))+order])
        native=emit_ir_from_ssa(reordered,physical)
        assert verify_and_score_ir(native)==objective
        proposal,cost,exact=measure(reordered,limit=3)
        if exact and proposal and cost<best:
            best,raw=cost,proposal
            print('exact replay',objective,iter_no,cost,breakdown(raw),flush=True)
    Path(out).write_text(raw)
    print('done',best,'checkpoints',len(rows)//3,flush=True)

if __name__=='__main__':
    {'export':export,'recover':recover}[sys.argv[1]](*sys.argv[2:])
