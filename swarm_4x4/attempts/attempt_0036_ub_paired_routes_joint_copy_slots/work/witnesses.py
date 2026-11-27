"""Materialize and score fresh schedules near the tight cutoff."""
from deep import *

def witnesses():
    count=0
    for key,seed,ar,roots,lo,hi in replay():
        if key.startswith('base'):
            continue
        if tuple((d,o.srcs) for _,d,o in ar)==tuple((d,o.srcs) for _,d,o in reference(seed)):
            continue
        status,bound,ir=allocate(seed,ar,roots,lo,hi,667,'capture')
        result=dict(key=key,status=status,bound=bound)
        if ir:
            score=ea.verify_and_score_ir(ir)
            path=W/f'witness_{key}.ir'
            path.write_text(ir)
            result.update(score=score,file=str(path))
            count+=1
        print(json.dumps(result),flush=True)
        if count>=7 or result.get('score',667)<667:
            break

if __name__=='__main__':
    import warnings
    warnings.filterwarnings('ignore',message='Unrecognized options')
    witnesses()
