"""Project the proved/conditional D+2P threshold, allowing clean directions to differ from frequent directions."""
from collections import Counter
from pathlib import Path
import json,subprocess

root=Path(__file__).resolve().parents[3]
def scan(cap, minimum="binary-122"):
    text=subprocess.check_output([root/'scripts/extremal-scan','joint-reserve','cases',str(cap),'--strict-incidence'],text=True)
    records=[]
    for line in text.splitlines():
        row=list(map(int,line.split()))
        c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d=row
        floor=122 if p<=38 else 121 if p<40 else 120
        def H(i):
            if minimum=="binary-122":return max(120+i+(i+3)//4, floor)
            for D in range(max(0,120-2*p),160):
                if 4*(D+2*p)<480+5*i:continue
                if D>p and D+2*p<=120:continue
                condition = 2*p < 32+D+(2*i if minimum.endswith("-freq") else 0)
                if condition and 4*(D+2*p)<int(minimum.split("-")[0])+5*i:continue
                return D+2*p
            raise ValueError((i,p,minimum))
        # Both covers have the same minimum number of distinct actual operands.
        # Clean has its own D + 2P floor, independently of the number c of frequent inputs.
        Z=min(32-j+2*max(H(c),H(j)) for j in range(33))
        fails=[]
        for S,b in [(4,m4+4),(9,r9+c-22)]:
            tests={'combined':2*H(c)<=n0+b+32+2*d+4*p,
                'paired':H(c)<=b+n1+d+2*p,
                'hall':Z<=2*(b+n0+d)+4*p,
                'copy':Z+64<=t0+n0+2*b+2*p,
                'creation':2*H(c)+64<=t0+b+32+2*p and (2*H(c)+64<t0+b+32+2*p or 2*H(c)<=n0+b+32+4*p)}
            fails += [name+str(S) for name,ok in tests.items() if not ok]
        records.append((row,fails))
    return {'method':minimum,'cap':cap,'initial':len(records),'surviving':sum(not f for _,f in records),'pairs':dict(Counter(str((r[0],r[7])) for r,f in records if not f)),**({'rows':records} if cap==445 else {})}
if __name__=='__main__':
    result=[scan(n,v) for v in ['binary-122','484','485','484-freq','485-freq'] for n in [445,446,447]]
    Path(__file__).with_name('near_frontier.json').write_text(json.dumps(result,indent=2)+'\n')
    for r in result:print({k:v for k,v in r.items() if k!='rows'})
