"""Translate between a canonical physical IR and the native DAG/tier search."""
from fused377 import *

def export(path, output):
    p,addresses=parse_ir_to_ssa(Path(path).read_text())
    with Path(output).open('w') as f:
        print(len(p.ops),len(p.outputs),file=f)
        for o in p.ops:
            print(o.srcs[0],o.srcs[1] if len(o.srcs)==2 else -1,file=f)
        print(*p.outputs,file=f)
        print(*(addr_cost(addresses[v]) for v in range(32+len(p.ops))),file=f)

def recover(path, log, output):
    p,_=parse_ir_to_ssa(Path(path).read_text())
    rows=Path(log).read_text().splitlines()
    best=verify_and_score_ir(Path(path).read_text())
    lead=Path(path).read_text()
    for i in range(0,len(rows)-2,3):
        objective,iter_no=map(int,rows[i].split())
        order=list(map(int,rows[i+1].split()))
        tiers=list(map(int,rows[i+2].split()))
        reordered=canonicalize_ssa(SSAProgram([p.ops[v-32] for v in order],p.outputs))
        n,birth,end,reads,_,_=extract_liveness_and_cliques(reordered)
        allocation=color_tiers_fast(n,birth,end,reads,[tiers[v] for v in list(range(32))+order])
        native=emit_ir_from_ssa(reordered,allocation)
        assert verify_and_score_ir(native)==objective
        proposal,cost,exact=measure(reordered,limit=3)
        if proposal and cost<best:
            best,lead=cost,proposal
            print('exact replay', objective,iter_no,cost,exact,flush=True)
        elif objective<best:
            best,lead=objective,native
            print('native replay',objective,iter_no,flush=True)
    Path(output).write_text(lead)
    print('done',best,'checkpoints',len(rows)//3,flush=True)

if __name__=='__main__':
    if sys.argv[1]=='export':
        export(*sys.argv[2:])
    else:
        recover(*sys.argv[2:])
