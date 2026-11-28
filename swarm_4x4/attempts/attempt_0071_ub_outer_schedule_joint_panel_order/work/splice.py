"""Exchange panel prefixes with equivalent live SSA boundaries, then exactly color."""
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import sys
from dual import ea

W=Path(__file__).resolve().parent

@dataclass
class Trace:
    path: Path
    p: object
    ids: dict
    semantic: dict
    arithmetic: dict
    cuts: dict

def load(path):
    p,_=ea.parse_ir_to_ssa(path.read_text())
    sem=ea.decompile_semantics(p)
    ids={i:(sem[i],0) for i in range(32)}
    ids.update({o.dest:(sem[o.dest],0) for o in p.ops if o.code!='copy'})
    counts=Counter()
    bits=0
    cuts={0:[0]}
    _,b,e,_,_,_=ea.extract_liveness_and_cliques(p)
    for i,o in enumerate(p.ops):
        if o.code=='copy':
            counts[sem[o.dest]]+=1
            ids[o.dest]=sem[o.dest],counts[sem[o.dest]]
        if o.code=='mul':
            _,c,m=sem[o.dest]
            bits|=1<<(c*4+(m.bit_length()-1))
        cuts.setdefault(bits,[]).append(i+1)
    return Trace(path,p,ids,sem,(b,e),cuts)

def splice(a,b,ca,cb,allow):
    pre=list(a.p.ops[:ca])
    vals=range(32+ca)
    mapping={}
    ident={a.ids[v]:v for v in vals}
    candidates={}
    for v in vals:
        candidates.setdefault(a.semantic[v],[]).append(v)
    live={v for v in range(32+cb) if b.arithmetic[1][v]>cb}
    for v in live:
        if v<32:
            mapping[v]=v
            continue
        s=b.ids[v]
        if s in ident:
            mapping[v]=ident[s]
        elif allow and s[0][0]!='C' and s[0] in candidates:
            options=candidates[s[0]]
            mapping[v]=max(options)
        else:return
    q=pre
    for o in b.p.ops[cb:]:
        v=32+len(q)
        ss=tuple(mapping[s] for s in o.srcs)
        q.append(ea.SSAOp(o.code,v,ss))
        mapping[o.dest]=v
    return ea.canonicalize_ssa(ea.SSAProgram(q,tuple(mapping[v] for v in b.p.outputs)))

def main(anchor,others):
    a=load(anchor)
    seen=set()
    counts=Counter()
    best=1000
    for path in others:
        b=load(path)
        for c,d in [(a,b),(b,a)]:
          for key,cuts in c.cuts.items():
            if key not in d.cuts:continue
            for ca in cuts:
              if ca<20 or ca>132:continue
              for cb in d.cuts[key]:
                pg=splice(c,d,ca,cb,True)
                if pg is None:continue
                id=tuple((o.code,*sorted(o.srcs)) for o in pg.ops),pg.outputs
                if id in seen:continue
                seen.add(id)
                assn,score,exact=ea.solve_tier_exact(pg,max_tier=8,cutoff=667,time_limit=.3)
                counts[score]+=1
                if assn:
                    ir=ea.emit_ir_from_ssa(pg,assn)
                    assert ea.verify_and_score_ir(ir)==score
                    if score<best:
                        best=score
                        (W/'splice.ir').write_text(ir)
                        print('BEST',score,exact,c.path,ca,d.path,cb,flush=True)
                    if score<665:
                        print('FINAL',len(seen),best,dict(counts),flush=True)
                        return
        print('done source',path,len(seen),best,flush=True)
    print('FINAL',len(seen),best,dict(counts),flush=True)
if __name__=='__main__':
    main(Path(sys.argv[1]),list(map(Path,sys.argv[2:])))
