"""Compare frontier liveness, minimum area and overlap bounds with replay."""
from collections import Counter
from itertools import chain
import random

from exchange import mandatory_rows, universal_cliques
from profile_dp import WORK, Window, bits, ea, profile_path


def paths(graph, prefix=(), state=0):
    if state not in graph[1]:
        yield prefix
        return
    for op,target in graph[1][state]:
        yield from paths(graph,prefix+(op,),target)


def audit():
    pg,addr = ea.parse_ir_to_ssa((WORK/"control.ir").read_text())
    base = [ea.addr_cost(addr[v]) for v in range(len(addr))]
    n = len(base)
    rng = random.Random(443)
    count = 0
    for left,right in [(4,10),(30,37),(52,59),(76,84),(91,98),(110,118),
                       (126,134),(129,137)]:
        win = Window(pg,left,right)
        graph = win.graph(10000)
        rows = mandatory_rows(graph,right-left,n)
        rows |= universal_cliques([win],win.exterior,n)
        profiles = [base]
        for _ in range(8):
            tiers = base.copy()
            for v in rng.sample(range(n),4):
                tiers[v] = min(7,max(1,tiers[v]+rng.choice([-1,1])))
            profiles.append(tiers)
        weights = [rng.randrange(-2,9) for _ in base]
        winners = [None] * len(profiles)
        for order in paths(graph):
            count += 1
            ops = pg.ops[:left] + [win.ops[i] for i in order] + pg.ops[right:]
            replay = ea.canonicalize_ssa(ea.SSAProgram(ops,pg.outputs))
            _,birth,end,_,_,_ = ea.extract_liveness_and_cliques(replay)
            values = [*range(32),*(op.dest for op in ops)]
            cuts = [sum(1 << v for v,b,e in zip(values,birth,end) if b <= d < e)
                    for d in range(len(ops)+1)]
            done = 0
            for depth,i in enumerate(order,1):
                done |= 1 << i
                assert graph[0][depth][done] == cuts[left+depth]
            assert all(any(row & cut == row for cut in cuts) for row in rows)
            live = cuts[left+1:right+1]
            area = sum(weights[v] for v in chain.from_iterable(map(bits,live)))
            for j,tiers in enumerate(profiles):
                if all(all(c <= 2*t-1 for t,c in Counter(tiers[v] for v in bits(cut)).items())
                       for cut in live):
                    pick = (0,area,order)
                    if winners[j] is None or pick < winners[j]:
                        winners[j] = pick
        for tiers,expected in zip(profiles,winners):
            assert profile_path(graph,tiers,weights) == expected
    print(count,"orders checked in eight fixed windows, 72 independently scored tier/profile cases")


if __name__=="__main__":
    audit()
