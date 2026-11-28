from low import *
from concurrent.futures import ProcessPoolExecutor
def run(args):
    c,limit,sym=args;rows,box,roles=model(c,inventory(c),sym);solver=Strong(rows,box,roles);p=solver.node(limit)
    if p:exact.verify(rows,box,p)
    record=dict(case=c,nodes=solver.nodes,proof=p,symmetry=sym)
    code=f"{c[0]}-{c[3]}-{int(sym)}-{limit}"
    (work/('result-'+code+'.json')).write_text(json.dumps(record,separators=(',',':'))+'\n');print(code,bool(p),solver.nodes,flush=True)
if __name__=='__main__':
    tasks=[(r['case'],int(sys.argv[1]),bool(int(sys.argv[2]))) for r in map(json.loads,(work/'low-45.jsonl').read_text().splitlines()) if not r.get('tag') and not r.get('proof') and (not int(sys.argv[2]) or r['case'][3]==1738)]
    with ProcessPoolExecutor(max_workers=3) as ex:list(ex.map(run,tasks))
