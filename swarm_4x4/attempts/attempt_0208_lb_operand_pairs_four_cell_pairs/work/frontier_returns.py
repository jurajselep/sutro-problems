"""Screen endpoint-count rows using Hall slack at four and nine cells."""
import sys
from collections import Counter

for path in sys.argv[1:]:
    allowances = Counter()
    with open(path) as rows:
        for line in rows:
            c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d = map(int,line.split())
            floor = max(120+c+(c+3)//4, 121 if p<40 else 0)
            if 4*p < 152+3*c+(c+3)//4 or (not path.endswith('-base.txt') and p<=38):
                floor = max(floor,122+c+c//4)
            def allowance(tier, mul):
                return (c+2*(tier+mul+n0+d)+4*p-32-2*floor)//2
            allowances[allowance(4,m4), allowance(9,c+r9-31)] += 1
    print(path, 'rows', sum(allowances.values()), 'allowance histogram', sorted(allowances.items()))
    for returns in range(1, 6):
        print(f'  require {returns} returns at four:', sum(n for (a,b),n in allowances.items() if a>=returns))
