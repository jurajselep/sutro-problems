from itertools import combinations
from collections import Counter
from subprocess import check_output
import json
front = json.load(open('../../attempts/attempt_0611_lb_native_frontier_character_groups/work/frontier.json'))
families = {(g['products'],d,g['frequent']) for g in front['caps'][0]['groups'] for d in g['surviving_directions']}
for p,d,c in sorted(families):
    rest = Counter()
    for b in range(2*c, 2*p-d+1):
        n=2*p-d-b
        for h in range(16):
            for u in range(16-h):
                for z in range(1+(4*d+8*p-480)//8):
                    spent=480+2*h+u+2*b+c+8*z
                    if spent>4*d+8*p: continue
                    f=(2+b)*u
                    if spent==4*d+8*p and u>0: f-=c*(u-1)
                    if f<max(0,2-h)*(d-n-z): continue
                    if h==2 and 6*n+b+4*f<224+c: continue
                    if h==3 and n+f<32: continue
                    if h==4 and n+f<32 and (b or u or 4*(d-n)+9*n<320): continue
                    rest[h]+=1
                    if (p,d,c) in [(39,46,2),(40,45,3),(42,42,4),(36,53,2),(38,51,4)]: print("detail",p,d,c,b,n,h,u,z,f,4*d+8*p-spent)
    print(p,d,c,dict(rest))
