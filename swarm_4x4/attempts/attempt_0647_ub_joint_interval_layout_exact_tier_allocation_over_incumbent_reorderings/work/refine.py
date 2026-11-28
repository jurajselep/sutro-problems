"""Check the tier relaxation against concrete optimal interval colorings."""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from time import perf_counter
import json,sys
from dag import w,n,render,score_4x4,control
sys.path.insert(0,str(next(w.parents[1].glob('attempt_0641*/work'))))
from exact_batch import check

def main(batch='top'):
    rows=[];best=score_4x4(control);paths=[];floor={}
    # Retain a complete independent exact assignment for the original 664 graph too.
    (w/'orig.ir').write_text(control);paths.append(w/'orig.ir')
    for i,line in enumerate((w/(batch+'.txt')).read_text().splitlines()):
        lb,*order=map(int,line.split())
        assert sorted(order)==list(range(32,n+32))
        text=render(order);cost=score_4x4(text);assert cost>=lb
        path=w/f'{batch}-{i:03}.ir';path.write_text(text);paths.append(path);floor[path.name]=lb
    start=perf_counter()
    with ProcessPoolExecutor(4) as pool:
        for row,ir in pool.map(check,paths):
            if row['file'] in floor:
                row['flow_floor']=floor[row['file']]
                if 'score' in row:assert row['score']>=row['flow_floor']
            rows.append(row)
            if ir is not None and row['score']<best:
                best=row['score'];(w/'winner.ir').write_text(ir)
                print('verified improvement',best,row['file'],flush=True)
    result=dict(best=best,solves=len(rows),seconds=perf_counter()-start,rows=rows)
    (w/(batch+'-exact.json')).write_text(json.dumps(result)+'\n')
    print('complete',best,len(rows),result['seconds'],flush=True)
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else 'top')
