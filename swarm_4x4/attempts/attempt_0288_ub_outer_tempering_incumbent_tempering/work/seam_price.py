"""Price joint route and reduction templates on both sides of an adjoint seam."""
from collections import defaultdict
from pathlib import Path
import sys
import time

from adjoint import WORK
sys.path.insert(0,str(next(WORK.parent.parent.glob("attempt_0228*/work"))))
from joint_routes import Trace, make_pattern, optimize
from exact_alloc import SSAOp, verify_and_score_ir


class SeamTrace(Trace):
    seam_tick = 0

    def input_patterns(self, owner, shift):
        yield from super().input_patterns(owner, shift)
        slots = tuple(t for _, t in self.uses[owner])
        anchors = [tick for tick in (self.seam_tick-1024,self.seam_tick,
                                     self.seam_tick+1024,self.seam_tick+2048)
                   if tick > 0]
        for anchor in anchors:
            for sign in (-1,1):
                tick = anchor + sign*(256+owner)
                possible = sum(1<<i for i, t in enumerate(slots) if t > tick)
                for mask in range(1,16):
                    if mask & ~possible or mask.bit_count() < 2:
                        continue
                    cp = ((tick,SSAOp("copy",ident,(owner,))),)
                    reads = [(ident if mask>>i&1 else owner,t) for i,t in enumerate(slots)]
                    yield make_pattern(cp,[(owner,0)],reads,
                                       tuple((t,v) for v,t in reads))

    def output_patterns(self, owner, shift):
        yield from super().output_patterns(owner, shift)
        index = owner-32
        leaves = self.mul[index]
        base = self.baseline[owner].ops
        for step, (time_tick, original) in enumerate(base):
            for offset in (-1024,1024,-2048,2048,-3072,3072):
                revised = time_tick+offset+768+index
                if abs(revised-self.seam_tick)>8192 or not 0<revised<self.exit:
                    continue
                by_value = dict((op.dest,(tick,op)) for tick,op in base)
                by_value[original.dest] = (revised,original)
                schedule = tuple(sorted(by_value.values()))
                births = {v:t for v,t in leaves}
                legal = True
                for tick,op in schedule:
                    if any(births.get(src,self.exit)>=tick for src in op.srcs):
                        legal = False
                        break
                    births[op.dest] = tick
                if legal:
                    out = self.baseline[owner].output
                    yield make_pattern(schedule,leaves,[(out,self.exit)],output=out)


def run(path,seconds):
    text = path.read_text()
    target = verify_and_score_ir(text)-1
    begin = time.monotonic()
    stats = defaultdict(int)
    for radius in (1,2,3):
        for seam in (16,32,48):
            for first in range(seam-radius,seam):
                for second in range(seam,seam+radius):
                    if time.monotonic()-begin >= seconds:
                        print("done",target+1,dict(stats),flush=True)
                        return
                    trace = SeamTrace(text)
                    trace.seam_tick = trace.math[seam][0]
                    products = (trace.math[first][1],trace.math[second][1])
                    # One closest capture per side and both participating reductions.
                    lhs, rhs = (tuple(trace.origins[s] for s in op.srcs) for op in products)
                    outputs = {32+trace.owners[op.dest][1] for op in products}
                    for side in (0,1,2):
                        group = (lhs[side],rhs[side]) if side < 2 else lhs+rhs
                        choices = set(group) | outputs
                        status,bound,witness = optimize(trace,choices,target,1.5,True,prune=True)
                        stats[status] += 1
                        print(seam,first,second,sorted(choices),status,bound,flush=True)
                        if witness is not None:
                            assert verify_and_score_ir(witness) <= target
                            text = witness
                            target = verify_and_score_ir(text)-1
                            (WORK/"price_best.ir").write_text(text)
                            print("best",target+1,flush=True)
                            break
    print("done",target+1,dict(stats),flush=True)


if __name__ == "__main__":
    run(Path(sys.argv[1]),float(sys.argv[2]))
