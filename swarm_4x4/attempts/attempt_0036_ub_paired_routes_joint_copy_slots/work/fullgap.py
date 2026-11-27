"""Allow one capture for moved inputs in every gap of the whole trace."""
from deep import *

def fullgap(mode):
    for key,seed,ar,roots,lo,hi in replay():
        if len(roots)<=4:
            yield key,seed,ar,roots,lo,hi,mode

if __name__=='__main__':
    import warnings
    warnings.filterwarnings('ignore',message='Unrecognized options')
    mode = sys.argv[1] if len(sys.argv)>1 else 'fullgap'
    with Pool(1) as pool:
        for rec in pool.imap_unordered(deep,it.islice(fullgap(mode),36)):
            print(json.dumps(rec),flush=True)
            if rec.get('score',667)<667:
                break
