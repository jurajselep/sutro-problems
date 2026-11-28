"""Compare arithmetic dependencies and identify physical replica lifetimes."""
from pathlib import Path
import sys
import search as s

def inspect(path):
    pg, addr=s.ea.parse_ir_to_ssa(Path(path).read_text())
    tags=s.ea.decompile_semantics(pg)
    _,birth,end,weight,*_=s.ea.extract_liveness_and_cliques(pg)
    dag=[]
    g=0
    uses={}
    for i,o in enumerate(pg.ops,1):
        if o.code!="copy":
            tag=tags[o.dest]
            dag.append((o.code,tag,tuple(sorted(tags[x] for x in o.srcs))))
            for a in o.srcs:
                uses.setdefault(a,[]).append(g)
            g+=1
    overlaps=[]
    for x in range(len(birth)):
        for y in range(x):
            if tags[x]==tags[y] and max(birth[x],birth[y])<min(end[x],end[y]):
                overlaps.append((tags[x],[(addr[v],birth[v],end[v],uses.get(v,[])) for v in (y,x)]))
    print(Path(path).name,"overlaps",overlaps)
    return dag,tuple(tags[i] for i in pg.outputs)

a,x=inspect(sys.argv[1])
for path in sys.argv[2:]:
    b,y=inspect(path)
    assert sorted(a)==sorted(b) and x==y
    print("same operand DAG and output order, arithmetic positions changed:",[k for k,pair in enumerate(zip(a,b)) if pair[0]!=pair[1]])
