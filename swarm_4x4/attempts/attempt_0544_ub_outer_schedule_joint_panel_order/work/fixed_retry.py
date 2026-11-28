"""Use integer capacity prices to rule out remaining timed sweep orders."""
import ast
import re
from seam import *

sys.path.insert(0, str(next(ROOT.glob('attempts/attempt_0316*/work'))))
from pricing import price

pattern = re.compile(r'^(\d+) False (\d+) (\d+) (\[.*?\]) (\[.*?\]) (\d+) (\d+)$')
seen=set()
for filename in sys.argv[1:]:
    for row in Path(filename).read_text().splitlines():
        m=pattern.fullmatch(row)
        if not m:
            continue
        _,improvement,cut,region,positions,a,b=map(ast.literal_eval,m.groups())
        order=splice(identity,region,positions)
        if order in seen:
            continue
        seen.add(order)
        assert valid(order)
        pg=ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in order],base.outputs))
        _, _, _, reads, cliques, peak=ea.extract_liveness_and_cliques(pg)
        caps=list(range(1,2*((peak+2)//2),2))
        floor,_,_=price(reads,{sum(1<<v for v in c):caps for c in cliques})
        print(Path(filename).name,region,positions,'FLOOR',floor/1024,flush=True)
        if floor<=665*1024:
            cost,exact,ir=allocate(order,4)
            print('RETRY',cost,exact,flush=True)
            if exact and ir and cost<=665:
                (W/f'fixed-retry-{len(seen)}.ir').write_text(ir)
                record=dict(order=order,region=region,target=[a,b],cut=cut,separator=separator(set(region)),
                            score=cost,improvement=improvement)
                (W/f'fixed-retry-{len(seen)}.json').write_text(json.dumps(record)+'\n')
