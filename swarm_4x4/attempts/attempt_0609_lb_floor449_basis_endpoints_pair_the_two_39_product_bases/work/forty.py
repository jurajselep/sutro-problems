from basis import *
for c,s in map(json.loads,(work/'near-survive.jsonl').read_text().splitlines()):
    if c[-1]!=[4] or c[5]:continue
    r=solve(c,*s[0],4,1)
    with (work/'forty.jsonl').open('a') as out:out.write(json.dumps(r)+'\n')
    print(r['case'][3:5],r['status'],r['seconds'],flush=True)
