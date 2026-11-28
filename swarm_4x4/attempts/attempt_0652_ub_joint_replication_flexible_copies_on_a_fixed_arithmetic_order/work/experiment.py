from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from time import perf_counter
import subprocess,os,json,sys
w=Path(__file__).resolve().parent
prior=next(w.parents[1].glob('attempt_0647*/work'))
sys.path.insert(0,str(next(w.parents[1].glob('attempt_0641*/work'))))
from exact_batch import check
def run(i,path):
    dest=w/'schedules'/str(i);dest.mkdir(exist_ok=True,parents=True)
    exact,ir=check(path);assert ir;seed=dest/'start.ir';seed.write_text(ir)
    env=dict(os.environ,SUTRO_REPLICA_INPUT=str(seed),SUTRO_REPLICA_OUTPUT=str(dest),SUTRO_REPLICA_MIP_SECONDS='3',OPENBLAS_NUM_THREADS='1')
    with (dest/'log').open('w') as out:
        result=subprocess.run([sys.executable,w/'replicate.py','4'],stdout=out,stderr=subprocess.STDOUT,env=env)
    if result.returncode:return {'name':path.name,'error':(dest/'log').read_text()[-500:]}
    r=json.loads((dest/'result.json').read_text());r['name']=path.name;r['index']=i
    print(i,path.name,r['control'],r.get('score'),r['oracle_lower'],flush=True)
    return r
paths=[]
for key,prefix in [('exact','flow'),('diversified-exact','diversified'),('tree-check','tree')]:
    rows=json.loads((prior/(key+'.json')).read_text())['rows']
    subset=[r for r in rows if r.get('score')==664 and r['file']!='orig.ir']
    subset.sort(key=lambda r:(r.get('flow_floor',665),r['file']))
    paths.extend(prior/r['file'] for r in subset[:12])
start=perf_counter()
with ThreadPoolExecutor(max_workers=4) as pool:
    rows=list(pool.map(run,range(len(paths)),paths))
(w/'schedule-result.json').write_text(json.dumps({'rows':rows,'seconds':perf_counter()-start})+'\n')
