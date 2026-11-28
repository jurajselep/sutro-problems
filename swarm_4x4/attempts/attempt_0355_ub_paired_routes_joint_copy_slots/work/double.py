"""Test whether a second overlapping branch subsidizes a measured handoff."""
from collections import Counter
from pathlib import Path
import ast
import random

from exchange import WORK, allocate, ea, graph, pairs, valid


def main():
    rng=random.Random(355)
    scores=Counter()
    for label in ('braid_0','beam','capture_0','capture_beam','mid_tier','tail','paused'):
        path=WORK/f'{label}.ir'
        if not path.exists():
            continue
        p,loc=ea.parse_ir_to_ssa(path.read_text())
        detail=ast.literal_eval(path.with_suffix('.txt').read_text())
        roots,uses=graph(p)
        primary=detail['replicas'][2]
        base_cuts=[c+31 for c in detail['cuts']]
        slot=detail.get('slot',1)
        _,born,ends,*_=ea.extract_liveness_and_cliques(p)
        hits=[v for v in loc if loc[v]==slot and roots[v]!=primary
              and any(born[v]<c-31<=ends[v] for c in base_cuts)]
        all_pairs=list(pairs(p))
        rng.shuffle(all_pairs)
        for a,b in all_pairs:
            if roots[a]==primary or a in hits or b in hits:
                continue
            group={v for v,_ in uses[a]+uses[b]}-{a,b}
            raw=[ea.SSAOp(op.code,op.dest,tuple(a if s==b else s for s in op.srcs))
                 for op in p.ops if op.dest not in (a,b)]
            first=next(i for i,op in enumerate(raw) if op.dest in group)
            last=max(i for i,op in enumerate(raw) if op.dest in group)
            source=roots[a]
            variants=[raw[:first]+[ea.SSAOp('copy',a,(source,))]+raw[first:]]
            variants.append([ea.SSAOp(op.code,op.dest,tuple(source if s==a else s for s in op.srcs))
                             for op in raw])
            for ops in variants:
                q=valid(ops,p.outputs)
                if q is None:
                    continue
                ids={op.dest:i for i,op in enumerate(ops,32)}
                _,birth,end,*_=ea.extract_liveness_and_cliques(q)
                elig=[ids[v] for v in hits if any(birth[ids[v]]<ids[c]-31<=end[ids[v]]
                                       for c in base_cuts if c in ids)]
                if not elig:
                    continue
                tier=ea.addr_cost(slot)
                newloc,score,exact=allocate(q,cutoff=666,eligible=elig,eligible_tier=tier,time_limit=1)
                scores['excluded or timeout' if newloc is None else score]+=1
                if newloc is None:
                    continue
                winner=next(v for v in elig if ea.addr_cost(newloc[v])==tier)
                addr=newloc[winner]
                newloc={i:slot if v==addr else addr if v==slot else v for i,v in newloc.items()}
                ir=ea.emit_ir_from_ssa(q,newloc)
                assert ea.verify_and_score_ir(ir)==score
                data=dict(label=label,secondary=(a,b,source),score=score,exact=exact,
                          competitor=winner,slot=slot,aligned=[ids[c]-31 for c in base_cuts if c in ids],
                          retain_copy=a in ids)
                print(data,flush=True)
                (WORK/f'double_{label}.ir').write_text(ir)
                (WORK/f'double_{label}.txt').write_text(repr(data)+'\n')
    print(dict(scores),flush=True)

if __name__=='__main__':
    main()
