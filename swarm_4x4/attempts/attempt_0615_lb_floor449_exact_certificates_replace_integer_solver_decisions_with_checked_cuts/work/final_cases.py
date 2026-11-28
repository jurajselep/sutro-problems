from strong import Strong
from exact import *
from concurrent.futures import ProcessPoolExecutor
def prove(item):
    c,s=item
    rows,box,roles=data(c,s[0]);pr=Strong(rows,box,roles)
    result=pr.node(800)
    if result:
        verify(rows,box,result)
        path=work/f'proofs-last{c[3]}x{c[4]}.jsonl'
        path.write_text(json.dumps(dict(case=c,proof=result),separators=(',',':'))+'\n')
    print(c[3:5],bool(result),pr.nodes,flush=True)
if __name__=='__main__':
    todo=set(map(int,sys.argv[1:]))
    with ProcessPoolExecutor(max_workers=3) as pool:
        list(pool.map(prove,[item for item in map(json.loads,(prior/'near-survive.jsonl').read_text().splitlines()) if item[0][4] in todo and item[0][3] in (2,12) and item[0][5]==0]))
