"""Cross-check graph live sets against SSA liveness on seeded legal paths."""
import random

import probe
from separator import live_graph

rng = random.Random(342)
for seam,lo,hi,before in [(14,121,137,[(129,124)]),(14,124,137,[]),
                          (7,44,63,[]),(7,43,63,[(50,48)]),(7,43,63,[(48,50)]),(11,76,94,[])]:
    left,right = [set(s) for s in probe.panels[seam:seam+2]]
    tags = [tag for tag,readers in probe.uses.items()
            if sum(probe.ops[i].code=='mul' for i in readers)==4]
    initial,layer,edges,live,_,_,_ = live_graph(lo,hi,left,right,before,tags,1,2)
    assert layer[0], seam
    for _ in range(100):
        node = initial
        path = [node]
        while edges.get(node):
            node = rng.choice(edges[node])
            path.append(node)
        order = (probe.identity[:lo]
                 +tuple(lo+(a[0]^b[0]).bit_length()-1 for a,b in zip(path,path[1:]))
                 +probe.identity[hi:])
        pos = {i:p for p,i in enumerate(order)}
        assert len(order) == len(probe.identity)
        assert all(pos[d]<pos[i] for i in order for d in probe.deps[i])
        assert all(pos[a]<pos[b] for a,b in before)
        sides = [i in left for i in order if i in left or i in right]
        assert sum(a!=b for a,b in zip(sides,sides[1:]))>=2
        assert probe.release(order)
        _,birth,end,_,_,_ = probe.a.extract_liveness_and_cliques(probe.trace(order))
        mapped = [*range(32),*(probe.ops[i].dest for i in order)]
        for cut,st in enumerate(path,lo):
            actual = sum(1<<v for v,b,e in zip(mapped,birth,end) if b<=cut<e)
            assert actual==live[st[0]],(seam,cut,actual,live[st[0]])
    print('OK',seam,lo,hi,100,flush=True)
