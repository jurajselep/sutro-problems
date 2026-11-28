from basis import *
from concurrent.futures import ProcessPoolExecutor
def check(a):
    case,ss=a
    ret=solve(case,*ss[0],90,2)
    print(case[4],ret['status'],ret['seconds'],flush=True)
    return ret
if __name__=='__main__':
    bad=[z['case'][4] for z in map(json.loads,(work/'forty.jsonl').read_text().splitlines()) if z['status']=='UNKNOWN']
    cases=[x for x in map(json.loads,(work/'near-survive.jsonl').read_text().splitlines()) if x[0][4] in bad and x[0][-1]==[4] and x[0][5]==0]
    with ProcessPoolExecutor(max_workers=3) as exe, (work/'retry.jsonl').open('w') as out:
        for ret in exe.map(check,cases):out.write(json.dumps(ret)+'\n');out.flush()
