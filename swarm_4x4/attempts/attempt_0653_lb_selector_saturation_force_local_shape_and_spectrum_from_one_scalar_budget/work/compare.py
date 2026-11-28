from pathlib import Path
from time import perf_counter
import json,sys,subprocess
w=Path(__file__).resolve().parent
sys.path.insert(0,str(next(w.parents[1].glob('attempt_0609*/work'))))
from general import options
leaves,pairs=options(1738,0)
reference={('L',*a) for a in leaves}|{('P',*a,*b) for a,b,_ in pairs}
start=perf_counter()
out=subprocess.check_output(['lake','env','lean','--run',w/'Catalogue.lean'],cwd=w/'lean',text=True)
elapsed=perf_counter()-start
actual=[(parts[0],*map(int,parts[1:])) for parts in map(str.split,out.splitlines())]
assert len(actual)==len(set(actual)) and set(actual)==reference
print(json.dumps({'singleton_labels':len(leaves),'doubleton_labels':len(pairs),'singleton_candidates':240,'doubleton_candidates':26880,'wall_seconds':elapsed,'candidates_per_second':27120/elapsed}))
