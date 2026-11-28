"""Freeze integer model coefficients independently of the proof search library."""
from exact import *
import gzip,hashlib
with gzip.open(work/'integer-models.jsonl.gz','wt',encoding='utf-8',compresslevel=9) as dest:
    for c,ss in map(json.loads,(prior/'near-survive.jsonl').read_text().splitlines()):
        if not c[-1]:continue
        rows,box,_=data(c,ss[0])
        dest.write(json.dumps(dict(case=c,bounds=box,rows=[[l,h,list(a.items())] for l,h,a in rows]),separators=(',',':'))+'\n')
