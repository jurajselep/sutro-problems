from finish import run,source,json
from concurrent.futures import ProcessPoolExecutor
c=next(r['case'] for r in map(json.loads,source.read_text().splitlines()) if r['case'][0]==36 and r['case'][3]==1738)
if __name__=='__main__':
    with ProcessPoolExecutor(max_workers=2) as pool:list(pool.map(run,[(c,25000,False),(c,4000,True)]))
