"""Regenerate the selected physical coalescence from its seed and order."""
from ast import literal_eval
from pathlib import Path
import sys

from bridge import allocate, ea, graph, make_trial
from dual import lifetimes


def run(recipe,witness):
    info=literal_eval(recipe.read_text())
    source=Path(info['seed'])
    seed,addr=ea.parse_ir_to_ssa(source.read_text())
    a,d=info['pair']
    _,uses=graph(seed)
    readers={v for v,_ in uses[a]+uses[d]}-{a,d}
    nodes={op.dest:ea.SSAOp(op.code,op.dest,tuple(a if s==d else s for s in op.srcs))
           for op in seed.ops if op.dest not in (a,d)}
    q,ids=make_trial(nodes,info['order'],readers,a,info['merged'][0],seed.outputs,info['offset'])
    b,e,_=lifetimes(q)
    sb,se,_=lifetimes(seed)
    cuts=[ids[v]-31 for v in ids if sb[a]<v-31<=se[a]]
    eligible=tuple(sorted(ids[v] for v in ids if v!=a and addr[v]>1
                          and any(b[ids[v]]<g<=e[ids[v]] for g in cuts)))
    loc,cost,exact=allocate(q,eligible=eligible,cutoff=info['score']+1,max_tier=8,time_limit=8)
    assert exact and cost==info['score']
    physical=ea.emit_ir_from_ssa(q,loc)
    assert physical==witness.read_text()
    print('Replayed selected physical IR byte for byte at score',cost)


if __name__=='__main__':
    run(*map(Path,sys.argv[1:]))
