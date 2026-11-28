"""Couple two capture tails and the adjacent adjoint reductions at terminal cuts."""
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
import random
import sys
import time

from packet import WORK, signature, routes
sys.path.insert(1,str(next(WORK.parent.parent.glob("attempt_0228*/work"))))
from joint_routes import Trace, make_pattern, optimize
from exact_alloc import SSAOp, parse_ir_to_ssa, verify_and_score_ir

CONTROL = (WORK/"incumbent.ir").read_text()

def topology(owner, candidate):
    positions = defaultdict(list)
    for i,(_,reader) in enumerate(candidate.routes):
        positions[reader].append((0,i))
    for _,op in reversed(candidate.ops):
        children = tuple(sorted(positions[op.dest]))
        if not children:
            return ()
        positions[op.srcs[0]].append((1,children))
    return tuple(sorted(positions[owner]))

class TailTrace(Trace):
    def __init__(self,text,control,forced):
        super().__init__(text)
        self.forced = forced
        self.control_routes = [topology(i,p) for i,p in enumerate(control.baseline[:32])]

    def input_patterns(self,owner,shift):
        uid = 4000+8*owner
        reads = tuple(t for _,t in self.uses[owner])
        old = self.control_routes[owner]
        baseline = self.baseline[owner]
        known = set()

        def valid(pattern):
            graph = topology(owner,pattern)
            return owner not in self.forced or graph != old

        for pat in super().input_patterns(owner,shift):
            if valid(pat):
                known.add(pat)
                yield pat

        # Both capture placements may occur on either side of the intervening
        # arithmetic, while each multiplication keeps its semantic operands.
        def cuts(read):
            slots = [read-96+owner,read-1024+96+owner]
            if owner >= 24:
                slots.append(read-2048+96+owner)
            return tuple(t for t in slots if t>0)

        for a,b in combinations(range(4),2):
            for t,u,chain in product(cuts(reads[a]),cuts(reads[b]),(0,1)):
                if not t < u:
                    continue
                for join in range(a+1,b+1):
                    sources = tuple(owner if i<a or join<=i<b else uid if i<b else uid+1
                                    for i in range(4))
                    sequence = ((t,SSAOp("copy",uid,(owner,))),
                                (u,SSAOp("copy",uid+1,(uid if chain else owner,))))
                    pat = make_pattern(sequence,((owner,0),),tuple(zip(sources,reads)),
                                       tuple(zip(reads,sources)))
                    if pat not in known and valid(pat):
                        known.add(pat)
                        yield pat

    def output_patterns(self,owner,shift):
        yield from super().output_patterns(owner,shift)
        cell = owner-32
        if cell not in (0,4,8,9,12,13):
            return
        # Re-anchor the same three tree nodes on final-packet product cuts.
        old = self.baseline[owner]
        ticks = [t for t,_ in self.math if t>self.exit-18000]
        for n in range(1,min(3,len(ticks))+1):
            for targets in combinations(ticks,n):
                times = {v:t for v,t in self.mul[cell]}
                new = []
                for i,(old_tick, op) in enumerate(old.ops):
                    anchor = targets[min(i,n-1)]+256+3*cell+i
                    tick = max(old_tick,anchor,max(times[v] for v in op.srcs)+1)
                    if tick >= self.exit:
                        break
                    new.append((tick,op))
                    times[op.dest] = tick
                if len(new)==len(old.ops):
                    yield make_pattern(new,self.mul[cell],[(old.output,self.exit)],output=old.output)

def main(path,output,seconds):
    end = time.monotonic()+seconds
    text = path.read_text()
    best = verify_and_score_ir(text)
    rr = random.Random(353)
    base = Trace(CONTROL)
    old_program,_ = parse_ir_to_ssa(CONTROL)
    old_math,old_routes = signature(old_program),routes(old_program)
    base_groups = [
        {28,29,3,45,44,40}, {28,29,45,44,40,32}, {28,29,41,45,36},
        {28,29,19,3,36,32}, {28,29,31,44,40,36}, {28,29,26,41,45},
    ]
    members = [*range(24,32),3,7,11,15,32,36,40,41,44,45]
    trials = 0
    results = defaultdict(int)
    while time.monotonic()<end:
        if trials < len(base_groups):
            owners = set(base_groups[trials])
            forced = {29}
        else:
            owners = set(rr.sample(members,rr.randrange(3,6)))
            forced = {rr.choice(sorted(owners & set(range(24,32)) or {29}))}
            owners.update(forced)
        trace = TailTrace(text,base,forced)
        # Stable order at the actual reassociation that distinguishes this trace.
        owners.discard(36)
        status,bound,ir = optimize(trace,owners,best-1,3.0,True,prune=True)
        trials += 1
        results[status] += 1
        print("trial",trials,status,bound,sorted(owners),sorted(forced),flush=True)
        if ir:
            candidate,_ = parse_ir_to_ssa(ir)
            if signature(candidate)==old_math or routes(candidate)==old_routes:
                print("filtered",verify_and_score_ir(ir),flush=True)
                continue
            best = verify_and_score_ir(ir)
            text = ir
            output.write_text(ir)
            print("best",best,flush=True)
    print("DONE",trials,best,dict(results),flush=True)

if __name__ == "__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]),float(sys.argv[3]))
