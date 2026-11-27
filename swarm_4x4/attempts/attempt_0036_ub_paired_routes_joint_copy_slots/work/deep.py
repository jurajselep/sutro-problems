"""Retry lowest-bound arithmetic orders with richer input copy topology."""
from bridge import *

def replay():
    one=Seed(ONE.read_text())
    last=Seed(LATE.read_text())
    tied=Seed(TIED.read_text())
    original=(W/'incumbent.ir').read_text()
    for j,(seed,roots,lo,hi) in enumerate([
        (one,{2,3,24,28},32,44),(tied,{3,29,30},44,58),
        (INC,{2,25,26},44,57),(last,{12,14,24,26},136,154),
        (tied,{2,3,4,18,29,30},48,62),(INC,{0,1,16,20},32,42),
        (last,{12,13,14,15},133,154),
    ]):
        yield f'base{j}',seed,reference(seed),roots,lo,hi
    for file,seed,section in [('within_first',one,'within'),('near_last',last,'near'),
                               ('near_shared',tied,'near'),('bridge2',INC,'bridge')]:
        rows=[json.loads(line) for line in (W/f'{file}.jsonl').open()]
        rows.sort(key=lambda x:x['bound'])
        seen=set()
        for rec in rows:
            if rec['bound']>667 or len(seen)>=22:
                break
            pair=rec['pair']
            if len(rec['trees']) not in (1,2):
                continue
            ar=rearrange(seed,pair,rec['moves'],rec['trees'],rec['delay'])
            k=tuple((d,o.srcs) for _,d,o in ar)
            if k in seen:
                continue
            seen.add(k)
            yield rec['key'],seed,ar,set(rec['roots']),min(pair)-4,max(pair)+5
    for row in [json.loads(line) for line in (W/'opening.jsonl').open()]:
        if row['bound']<=666.5:
            _,pair,slots,trees,style,hold,mode,_=next(job for job in jobs('opening')
                                                  if job[0]==row['key'])
            ar=timeline(pair,slots,trees,style,hold)
            yield row['key'],INC,ar,{v for m in pair for v in sources[m]},min(pair)-3,max(pair)+4

def arglist():
    items=list(replay())
    for mode in ('capture','relay','fork'):
        for key,seed,ar,rs,lo,hi in items if mode!='fork' else items[:35]:
            if mode=='fork' and len(rs)>5:
                continue
            yield key,seed,ar,rs,lo,hi,mode

def deep(case):
    key,seed,ar,rs,lo,hi,mode=case
    status,bound,ir=allocate(seed,ar,rs,lo,hi,666,mode)
    row=dict(key=key,status=status,bound=bound,roots=sorted(rs),mode=mode,limits=[lo,hi])
    if ir:
        p=W/f'deep_{mode}_{key}.ir'
        p.write_text(ir)
        row.update(score=ea.verify_and_score_ir(ir),file=str(p))
    return row

if __name__=='__main__':
    import warnings
    warnings.filterwarnings('ignore',message='Unrecognized options')
    with Pool(1) as pool:
        for rec in pool.imap_unordered(deep,arglist()):
            print(json.dumps(rec),flush=True)
            if rec.get('score',667)<667:
                break
