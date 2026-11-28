"""Serialize or verify the native seam-only order and exact tier placement."""
import argparse

from seam import WORK, alloc, base, ops, panels, release, tags, uses

def encode(seam, anchor, output, mixed):
    order=tuple(map(int,(WORK/f"{anchor}.order").read_text().split()))
    lo=panels[seam-1][-1]+1
    left,right=panels[seam:seam+2]
    hi=right[-1]+1
    while hi<len(ops) and ops[hi].code!="mul":
        hi+=1
    assert order[:lo]==tuple(range(lo)) and order[hi:]==tuple(range(hi,len(ops)))
    ir=(WORK/f"{anchor}.ir").read_text()
    scored=alloc.verify_and_score_ir(ir)
    _,placement=alloc.parse_ir_to_ssa(ir)
    pos={i:j for j,i in enumerate(order)}
    colors=[alloc.addr_cost(placement[v if v<32 else 32+pos[v-32]]) for v in range(32+len(ops))]
    tag_id={tag:i for i,tag in enumerate(uses)}
    rows=[
        [lo,hi,scored,int(mixed)],order,colors,
        [max(uses[t]) for t in uses],
    ]
    rows.extend((int(v in base.outputs),tag_id.get(tags[v],-1)) for v in range(32+len(ops)))
    rows.extend((1 if i in left else 2 if i in right else 0,len(op.srcs),*op.srcs) for i,op in enumerate(ops))
    output.write_text("".join(" ".join(map(str,row))+"\n" for row in rows))

def decode(raw, prefix):
    lines=raw.read_text().splitlines()
    order,colors=[tuple(map(int,line.split())) for line in lines]
    assert release(order)
    trace=alloc.canonicalize_ssa(alloc.SSAProgram([ops[i] for i in order],base.outputs))
    n,b,e,r,_,_=alloc.extract_liveness_and_cliques(trace)
    tiers=[colors[v] for v in [*range(32),*(i+32 for i in order)]]
    placement=alloc.color_tiers_fast(n,b,e,r,tiers)
    ir=alloc.emit_ir_from_ssa(trace,placement)
    scored=alloc.verify_and_score_ir(ir)
    assert scored==sum(a*b for a,b in zip(tiers,r))
    (WORK/f"{prefix}.ir").write_text(ir)
    (WORK/f"{prefix}.order").write_text(lines[0].strip()+"\n")
    print(scored,release(order))

if __name__=="__main__":
    from pathlib import Path
    p=argparse.ArgumentParser()
    sub=p.add_subparsers(dest="mode",required=True)
    a=sub.add_parser("encode")
    a.add_argument("seam",type=int)
    a.add_argument("anchor")
    a.add_argument("output",type=Path)
    a.add_argument("--mixed",action="store_true")
    b=sub.add_parser("decode")
    b.add_argument("input",type=Path)
    b.add_argument("prefix")
    args=p.parse_args()
    if args.mode=="encode":
        encode(args.seam,args.anchor,args.output,args.mixed)
    else:
        decode(args.input,args.prefix)
