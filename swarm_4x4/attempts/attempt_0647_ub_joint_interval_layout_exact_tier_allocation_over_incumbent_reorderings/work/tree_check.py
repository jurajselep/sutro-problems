from concurrent.futures import ProcessPoolExecutor
from time import perf_counter
import json
import dag
from refine import check,w,score_4x4
def main():
    pool=json.loads((w/'tree-pool.json').read_text());paths=[];bounds={};rows=[]
    for i,(lb,graph,order) in enumerate(pool):
        lines=(w/(graph+'.txt')).read_text().splitlines()[1:-1]
        dag.src=[[int(x) for x in line.split() if int(x)>=0] for line in lines]
        text=dag.render(order);cost=score_4x4(text);assert lb<=cost
        path=w/f'tree-{i:03}.ir';path.write_text(text);paths.append(path);bounds[path.name]=lb
    best=664;start=perf_counter()
    with ProcessPoolExecutor(4) as proc:
        for row,ir in proc.map(check,paths):
            row['flow_floor']=bounds[row['file']]
            if ir:assert row['score']>=row['flow_floor']
            if ir and row['score']<best:
                best=row['score'];(w/'tree-winner.ir').write_text(ir);print('verified',best,flush=True)
            rows.append(row)
    (w/'tree-check.json').write_text(json.dumps(dict(best=best,rows=rows,seconds=perf_counter()-start))+'\n')
    print('best',best,'solves',len(rows),'seconds',perf_counter()-start)
if __name__=='__main__':main()
