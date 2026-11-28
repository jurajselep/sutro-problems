from search import *

for i,tile in enumerate(sorted(tiles,key=lambda x:max(x[3])-min(x[3]))):
    for kind in ('winograd','strassen','winograd_alt','winograd_transpose','winograd_transpose_alt'):
        best=10**9
        for flips in it.product(range(2),repeat=3):
            old,new,p=prepare(tile,flips,kind)
            # Anchor either at the original pair formation or at the first exterior read.
            for shift in (0,8,-8,20):
                q=schedule(old,new,[x+shift for x in p],{})
                ir,cost,exact=measure(q)
                print(i,kind,flips,shift,cost,exact,flush=True)
                if ir and cost<best:
                    best=cost
                    path=Path(f'work/sym_{i}_{kind}.ir')
                    path.write_text(ir)
                    import json
                    path.with_suffix('.json').write_text(json.dumps([flips,[x+shift for x in p],[]]))
