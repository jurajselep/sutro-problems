"""Drive fixed-window tier-frontier DP and replay schedules through exact allocation."""
import argparse
from collections import Counter
from pathlib import Path
import random
import subprocess
import sys

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
sys.path.insert(0, str(next(SWARM.glob("attempts/attempt_0075*/work"))))
import exact_alloc as ea
from pricing import price, mandatory


class Trace:
    def __init__(self, ir):
        self.pg, addresses = ea.parse_ir_to_ssa(ir)
        self.tiers = [ea.addr_cost(addresses[v]) for v in range(len(addresses))]
        self.n, self.birth, self.end, self.reads, _, _ = ea.extract_liveness_and_cliques(self.pg)
        self.score = sum(t * r for t, r in zip(self.tiers, self.reads))
        self.m = len(self.pg.ops)
        self.spans = sum(e - b for b, e in zip(self.birth, self.end))
        assert all(self.reads)

    def request(self, left, right, incoming, beam, target, salt):
        m = right-left
        births = [op.dest for op in self.pg.ops[left:right]]
        variables = list(incoming) + births
        slots = {v: k for k, v in enumerate(variables)}
        others = [v for v in range(self.n) if v not in slots]
        fixed_cost = sum(self.reads[v] * self.tiers[v] for v in others)
        ingress = [v for v in range(self.n) if self.birth[v] <= left < self.end[v]]
        relevant = ingress + births
        assert all(v in ingress for v in incoming)
        users = [[] for _ in range(self.n)]
        dependencies = []
        for i, op in enumerate(self.pg.ops[left:right]):
            mask = 0
            for v in set(op.srcs):
                users[v].append(i)
                relative = self.birth[v]-left-1
                if relative >= 0:
                    mask |= 1 << relative
            dependencies.append(mask)
        constraints = {}
        for g in (*range(left+1), *range(right, self.m+1)):
            members = sum(1 << k for k, v in enumerate(variables)
                          if self.birth[v] <= g < self.end[v])
            if not members:
                continue
            counts = Counter(self.tiers[v] for v in others if self.birth[v] <= g < self.end[v])
            caps = [2*t-1-counts[t] for t in range(1,8)]
            if members in constraints:
                caps = [min(a,b) for a,b in zip(caps,constraints[members])]
            constraints[members] = caps
        lines = [(m,len(relevant),len(incoming),len(constraints),beam,target-fixed_cost,salt),
                 dependencies]
        for v in relevant:
            lines.append((sum(1 << i for i in users[v]),max(-1,self.birth[v]-left-1),
                          self.reads[v],0 if v in slots else self.tiers[v],
                          int(self.end[v]>right),slots.get(v,-1)))
        lines.extend((mask,*caps) for mask,caps in constraints.items())
        mandatory_rows = mandatory(self,left,right,relevant,slots,users,dependencies)
        for mask,caps in constraints.items():
            if mask in mandatory_rows:
                caps = [min(a,b) for a,b in zip(caps,mandatory_rows[mask])]
            mandatory_rows[mask]=caps
        floor, excess, priced = price([self.reads[v] for v in variables],mandatory_rows)
        assert floor <= 1024*(self.score-fixed_cost)
        lines.extend([(floor,),*excess,(len(priced),),*priced])
        data = "\n".join(" ".join(map(str,line)) for line in lines)+"\n"
        result = subprocess.run([WORK/"frontier"], input=data, text=True,
                                capture_output=True, check=True, timeout=12)
        orders = []
        stats = ()
        for line in result.stdout.splitlines():
            kind, *fields = line.split()
            if kind == "stats":
                stats = tuple(map(int,fields))
            if kind != "solution":
                continue
            spent, penalty, *edits = map(int,fields)
            order = tuple(range(left)) + tuple(left+i for i in edits[2*len(incoming)::2]) + tuple(range(right,self.m))
            coloring = self.tiers.copy()
            for v, t in zip(incoming,edits[1:2*len(incoming):2]):
                coloring[v] = t
            for i,t in zip(edits[2*len(incoming)::2],edits[2*len(incoming)+1::2]):
                coloring[births[i]] = t
            orders.append((order,coloring,spent+fixed_cost,penalty))
        return orders,(*stats, floor/1024+fixed_cost)

    def replay(self, order, coloring, expected):
        pg = ea.SSAProgram([self.pg.ops[i] for i in order], self.pg.outputs)
        consistent = ea.canonicalize_ssa(pg)
        tiers = coloring[:32] + [coloring[op.dest] for op in pg.ops]
        n,b,e,reads,_,_ = ea.extract_liveness_and_cliques(consistent)
        placement = ea.color_tiers_fast(n,b,e,reads,tiers)
        ir = ea.emit_ir_from_ssa(consistent,placement)
        assert ea.verify_and_score_ir(ir) == expected
        return consistent, ir, sum(ei-bi for bi,ei in zip(b,e))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--anchor",type=Path,default=WORK/"control.ir")
    parser.add_argument("--windows",default="118:137,108:123,86:101")
    parser.add_argument("--beam",type=int,default=1500)
    parser.add_argument("--target",type=int,default=665)
    parser.add_argument("--swaps",type=int,default=0)
    parser.add_argument("--samples",type=int,default=1)
    parser.add_argument("--label",default="pilot")
    parser.add_argument("--seed",type=int,default=316)
    parser.add_argument("--replay",type=int,default=3)
    parser.add_argument("--boundary",choices=("random","turnover","all"),default="random")
    args=parser.parse_args()
    trace=Trace(args.anchor.read_text())
    rng=random.Random(args.seed)
    seen={tuple(range(trace.m))}
    best=(10000,10000)
    sizes=Counter()
    scores=Counter()
    for window in args.windows.split(","):
        left,right=map(int,window.split(":"))
        ranked=[v for v in range(trace.n) if trace.birth[v]<=left<trace.end[v]]
        for sample in range(args.samples):
            # Favor boundary values that turn over near the window, with some persistent values.
            if args.boundary=="all":
                incoming=ranked
            elif args.boundary=="turnover":
                turning=[v for v in ranked if trace.end[v]<=right]
                rng.shuffle(turning)
                staying=[v for v in ranked if trace.end[v]>right]
                rng.shuffle(staying)
                incoming=sorted((turning+staying)[:args.swaps])
            else:
                incoming=sorted(rng.sample(ranked,args.swaps)) if args.swaps else []
            if right-left+len(incoming)>63:
                print(window,sample,"WIDTH",flush=True)
                continue
            try:
                solutions,stats=trace.request(left,right,incoming,args.beam,args.target,rng.randrange(100000))
            except subprocess.TimeoutExpired:
                print(window,sample,incoming,"TIMEOUT",flush=True)
                continue
            if stats:
                sizes.update(dict(zip(("generated","dominated","trimmed"),stats[:3])))
            accepted=[]
            for order,tiers,score,_ in solutions:
                if order in seen:
                    continue
                seen.add(order)
                pg,ir,span=trace.replay(order,tiers,score)
                alloc,cost,exact=ea.solve_tier_exact(pg,cutoff=score+1,max_tier=8,time_limit=1)
                if alloc:
                    assert cost<=score
                    score=cost
                    ir=ea.emit_ir_from_ssa(pg,alloc)
                    assert ea.verify_and_score_ir(ir)==score
                else:
                    exact=False
                accepted.append((score,exact))
                scores[score]+=1
                if (score,span)<best:
                    best=score,span
                    (WORK/f"{args.label}.ir").write_text(ir)
                    (WORK/f"{args.label}.order").write_text(repr(order)+"\n")
                    print("best",best,window,incoming,flush=True)
                if len(accepted)>=args.replay:
                    break
            print(window,sample,incoming,stats,len(solutions),accepted,flush=True)
            if best[0]<665:
                print("summary",best,sizes,scores,flush=True)
                return
    print("summary",best,sizes,scores,flush=True)


if __name__=="__main__":
    main()
