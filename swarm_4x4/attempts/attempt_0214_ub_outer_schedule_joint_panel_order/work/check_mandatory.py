"""Validate the necessary cliques against sampled complete schedules."""
import random

from deadlines import complete, graph
from mandatory import must_cliques
from seam import WORK, alloc, base, ops, panels

rng=random.Random(214)
orders=[tuple(map(int,line.split())) for line in (WORK/"ribbon.tab").read_text().splitlines()]
checks=0
for seam,bound,*products in rng.sample(orders,40):
    lo=panels[seam-1][-1]+1
    hi=panels[seam+1][-1]+1
    while hi<len(ops) and ops[hi].code!="mul":
        hi+=1
    cliques=must_cliques(lo,hi,products)
    edges=graph(lo,hi,products)
    for _ in range(6):
        order=complete(lo,hi,products,edges,rng)
        trace=alloc.canonicalize_ssa(alloc.SSAProgram([ops[i] for i in order],base.outputs))
        actual=alloc.extract_liveness_and_cliques(trace)[-2]
        numbering=[*range(32),*(i+32 for i in order)]
        cuts=[{numbering[v] for v in cut} for cut in actual]
        for clique in cliques:
            assert any(set(clique)<=cut for cut in cuts)
            checks+=1
print("verified",checks,"necessary clique assertions over",40*6,"complete schedules")
