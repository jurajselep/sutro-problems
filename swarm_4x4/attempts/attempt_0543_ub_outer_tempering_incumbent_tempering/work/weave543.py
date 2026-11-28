"""Exchange independent arithmetic packets across a regenerated input relay."""
from pathlib import Path
import argparse
import random
import time

from adjoint543 import (
    WORK, SSAProgram, adjoint_leaves, canonicalize_ssa, copy_signature, fingerprint,
    emit_ir_from_ssa, parse_ir_to_ssa, reroute, solve_tier_exact, verify_and_score_ir,
)


def packets(program, reach):
    direct = {o.dest:set(o.srcs) for o in program.ops}
    for center, op in enumerate(program.ops):
        if op.code != "copy":
            continue
        lo = max(0,center-reach)
        hi = min(len(program.ops),center+reach+1)
        steps = list(range(lo,hi))
        left = [i for i in steps if i < center and program.ops[i].code != "copy"]
        right = [i for i in steps if i > center and program.ops[i].code != "copy"]
        for a,b in ((a,b) for a in left for b in right):
            for advance,delay in ((1,1),(2,3),(4,4),(reach,reach)):
                order = sorted(steps,key=lambda i: i+delay if i == a else
                               i-advance if i == b else i)
                suffix = list(order)
                so_far = {x.dest for x in program.ops[:lo]} | set(range(32))
                ordering = []
                while suffix:
                    rank,i = next((rank,i) for rank,i in enumerate(suffix)
                                  if direct[program.ops[i].dest] <= so_far)
                    del suffix[rank]
                    ordering.append(i)
                    so_far.add(program.ops[i].dest)
                exchanges = sum(x!=y for x,y in zip(steps,ordering))
                if exchanges < 3:
                    continue
                yield center,a,b, SSAProgram(
                    program.ops[:lo]+[program.ops[i] for i in ordering]+program.ops[hi:],
                    program.outputs)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("reference",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--seconds",type=float,default=100)
    parser.add_argument("--trials",type=int,default=0)
    parser.add_argument("--span",type=int,default=6)
    parser.add_argument("--cap",type=int,default=665)
    parser.add_argument("--seed",type=int,default=543)
    args=parser.parse_args()
    rng=random.Random(args.seed)
    incumbent=parse_ir_to_ssa((WORK/"incumbent.ir").read_text())[0]
    reference=parse_ir_to_ssa(args.reference.read_text())[0]
    leaves=adjoint_leaves(incumbent)
    # B[3,3]: start a capture for the first reader, then create its child
    # at the same cut for the remaining three readers.
    first=(0,)
    root=reroute(reference,leaves,31,((first,None),((1,2,3),first)),(0,-3))
    ref_fingerprint=fingerprint(reference,leaves)
    old_codes=[c for c,_ in fingerprint(incumbent,leaves)]
    old_routes=copy_signature(incumbent)
    trials=list(packets(root,args.span))
    rng.shuffle(trials)
    seen=set()
    best=args.cap+1
    n=0
    deadline=time.monotonic()+args.seconds
    for cut,left,right,p in trials:
        if time.monotonic() >= deadline or (args.trials and n >= args.trials):
            break
        sig=fingerprint(p,leaves)
        if sig == ref_fingerprint or [c for c,_ in sig] == old_codes:
            continue
        p=canonicalize_ssa(p)
        key=(tuple(p.ops),p.outputs)
        if key in seen:
            continue
        seen.add(key)
        n+=1
        assign,cost,proof=solve_tier_exact(p,cutoff=best,time_limit=.6)
        if assign is not None:
            assert copy_signature(p) != old_routes
            text=emit_ir_from_ssa(p,assign)
            assert verify_and_score_ir(text)==cost
            args.output.write_text(text)
            print("witness",n,cost,proof,cut,left,right,flush=True)
            best=cost
    print("done",len(trials),n,best,flush=True)


if __name__=="__main__":
    main()
