"""Retest the lowest scoring measured paired orders with new capture slots."""
from deep import *

def measured():
    trials=[]
    for kind in ('beam','shared_swap','full','swap'):
        for line in (P/f'{kind}.jsonl').read_text().splitlines():
            row=json.loads(line)
            if row.get('seed')!='incumbent':
                continue
            for score,name,_ in row.get('verified',[]):
                if score<=668:
                    trials.append((score,kind,name))
    seen=set()
    for j,(score,kind,name) in enumerate(sorted(trials)):
        path=P/kind/name
        if not path.exists():
            continue
        seed=Seed(path.read_text())
        ar=reference(seed)
        sig=tuple((op.code,tuple(seed.roots.get(v,v) for v in op.srcs))
                  for op in seed.pg.ops)
        if sig in seen:
            continue
        seen.add(sig)
        fields=name.split('_')
        if kind=='beam':
            anchors=[int(fields[2]),int(fields[9])]
        elif kind=='full':
            anchors=[int(fields[2]),int(fields[3])]
        else:
            anchors=[int(fields[1]),int(fields[3])]
        low,high=min(anchors)-4,max(anchors)+5
        narrow={seed.roots[v] for _,d,o in ar if o.code=='mul' and
                any(abs(d-a)<=1 for a in anchors) for v in o.srcs}
        roots={seed.roots[v] for _,d,o in ar if o.code=='mul' and
               any(abs(d-a)<=5 for a in anchors) for v in o.srcs}
        old={seed.roots[o.dest] for o in seed.pg.ops if o.code=='copy' and low<=o.dest<=high}
        if high-low>35:
            # Avoid inventing one huge panel around far-apart measured moves.
            for a in anchors:
                selected={seed.roots[v] for _,d,o in ar if o.code=='mul' and abs(d-a)<=3
                          for v in o.srcs}
                yield f'measured{j}_{kind}_{a}',seed,ar,selected,a-4,a+5,'capture'
        else:
            yield f'measured{j}_{kind}_b',seed,ar,roots,low,high,'capture'
            if len(narrow)<=8:
                yield f'measured{j}_{kind}_n',seed,ar,narrow | old,low,high,'relay'

if __name__=='__main__':
    import warnings
    warnings.filterwarnings('ignore',message='Unrecognized options')
    with Pool(1) as pool:
        for rec in pool.imap_unordered(deep,measured()):
            print(json.dumps(rec),flush=True)
            if rec.get('score',667)<667:
                break
