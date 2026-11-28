"""Cross-check mandatory overlap against every order in several small windows."""
from pathlib import Path
from search import Trace, WORK, ea
from mandatory_graph import indexed_bits, windows_graph


def all_orders(trace, lo, hi):
    deps=[sum(1<<(trace.birth[v]-lo-1) for v in set(op.srcs) if trace.birth[v]>lo)
          for op in trace.pg.ops[lo:hi]]
    full=(1<<len(deps))-1
    def visit(done, prefix):
        if done==full:
            yield tuple(range(lo))+prefix+tuple(range(hi,trace.m))
        else:
            for i in indexed_bits(full^done):
                if not deps[i]&~done:
                    yield from visit(done|(1<<i),prefix+(lo+i,))
    yield from visit(0,())


def check(trace,order,edges):
    birth=[0]*trace.n
    end=[0]*trace.n
    for g,i in enumerate(order,1):
        op=trace.pg.ops[i]
        birth[op.dest]=g
        for v in op.srcs:
            end[v]=g
    for v in trace.pg.outputs:
        end[v]=trace.m+1
    for a,b in edges:
        assert max(birth[a],birth[b])<min(end[a],end[b])


base=Trace((WORK/"control.ir").read_text())
count=0
for lo,hi in ((0,8),(26,35),(57,66),(90,100),(109,119),(122,132),(127,137)):
    pair=(lo,lo+1)
    graphs=[windows_graph(base,lo,hi,edges) for edges in ((),(pair,),(pair[::-1],))]
    all_edges=[[(a,b) for a,nbrs in enumerate(graph) for b in indexed_bits(nbrs) if a<b]
               if graph else None for graph in graphs]
    tested=0
    for order in all_orders(base,lo,hi):
        branch=1+(order.index(pair[0])>order.index(pair[1]))
        assert all_edges[branch] is not None
        check(base,order,all_edges[0])
        check(base,order,all_edges[branch])
        tested+=1
    count+=tested
    print("mandatory overlap",lo,hi,tested)
print("audited legal orders",count)
candidate=Trace((WORK.parent/"candidate"/"best_4x4.ir").read_text())
assert ea.verify_classical_ssa(candidate.pg)
peak=ea.extract_liveness_and_cliques(candidate.pg)[-1]
universal=(peak+2)//2
ea.TIER_CAPS_8=tuple(range(1,2*universal,2))
alloc,objective,exact=ea.solve_tier_exact(candidate.pg,max_tier=universal,time_limit=6)
assert alloc and objective==candidate.score and exact
print("exact fixed-trace",objective,"peak",peak,"sufficient tier",universal)
for label,tr in (("dispatch",base),("candidate",candidate)):
    semantics=ea.decompile_semantics(tr.pg)
    windows={semantics[v]: (tr.birth[v]-1,tr.end[v]-1,tr.end[v]-tr.birth[v])
             for v in range(32,tr.n) if semantics[v] in {("B",3,1),("C",8,8),("C",13,7)}}
    print(label,tr.score,tr.spans,windows)
