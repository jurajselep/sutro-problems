"""Project the same-trace mixed-cover budget and clean endpoint visibility."""
import json
from collections import Counter
from pathlib import Path
from math import gcd
from z3 import Int, Or, Solver, sat

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
source = next(ATTEMPTS.glob('attempt_0237_*/work/frontier448.txt'))
archive = []
for line in source.read_text().splitlines():
    head, tail = line.split('|')
    idx,D,*_ = map(int,head.split())
    c,n0,n1,n4,m,q,t,p,q1,e,r9,r16,r25,d = map(int,tail.split())
    if p <= 38 or 4*p < 152+3*c+(c+3)//4:
        archive.append(dict(idx=idx,D=D,c=c,n0=n0,n1=n1,n4=n4,m4=m,q4=q,
                            t=t,p=p,q1=q1,e4=e,r9=r9,r16=r16,r25=r25,d=d))

def check(row, *, mixed: bool):
    p,D,c,n0,m4,d,r9,r16,r25 = (row[key] for key in ('p','D','c','n0','m4','d','r9','r16','r25'))
    clean, injection, M9, M16, M25 = map(Int,('clean','injection','M9','M16','M25'))
    solver=Solver()
    solver.add(clean>=0,injection>=0,M9>=0,M16>=0,M25>=0,
               485+5*clean<=4*D+8*p,
               # All modelled branches have sufficient Q+exit floor.
               M9+31<=r9+c, M16+17<=r16+c,M25+7<=r25+c)
    for S, M in ((4,m4),(9,M9),(16,M16),(25,M25)):
        if S!=4 and not mixed:
            continue
        N=S+n0+M
        solver.add(32+2*D+injection<=clean+2*(N+d))
        for i in range(12):
            solver.add(Or(injection!=i,32+2*D+injection<=clean+2*(N+2**i-1)))
    return solver.check()==sat

def multiplier_search():
    """Search the raw-cover and visibility rows for exact clean elimination."""
    combinations = []
    for raw in range(1, 11):
        for visibility in range(1, 11):
            if raw != 5*visibility or gcd(raw, visibility) != 1:
                continue
            combinations.append({
                'raw_multiplier': raw,
                'visibility_multiplier': visibility,
                'aggregate': {
                    'supply': 2*raw, 'P': 8*visibility, 'D': 4*visibility-2*raw,
                    'mixed': -raw, 'constant': -32*raw-485*visibility,
                },
                'divisor': 2*raw,
            })
    assert len(combinations)==1
    return combinations[0]


if __name__=='__main__':
    certificate=multiplier_search()
    a=certificate['aggregate']
    divisor=certificate['divisor']
    results=[]
    for row in archive:
        p,D,c,n0,m4,d,r9,r16,r25 = (row[key] for key in ('p','D','c','n0','m4','d','r9','r16','r25'))
        limits={4:n0+m4+d+4,9:n0+r9+c+d-22,
                16:n0+r16+c+d-1,25:n0+r25+c+d+18}
        # Mixed is nonnegative. Setting its demand to zero weakens the cut.
        numer=-(a['constant'] + a['D']*D + a['P']*p)
        ceil_supply=-(-numer//divisor)
        excludes=[S for S,N in limits.items() if N<ceil_supply]
        old=check(row,mixed=False)
        new=check(row,mixed=True)
        assert not (new and excludes)
        results.append(dict(row=row,unrounded_floor=[numer,divisor],
                            rounded_supply_floor=ceil_supply,supply_upper=limits,
                            rounded_exclusions=excludes,old_lift=old,new_lift=new))
    for r in results:
        print(r['row']['idx'],r['rounded_exclusions'],r['old_lift'],r['new_lift'])
    print('rounded excluded by tier',dict(Counter(s for r in results for s in r['rounded_exclusions'])))
    print('scoped rows',len(results),'four-only',sum(r['old_lift'] for r in results),
          'four+9+16+25',sum(r['new_lift'] for r in results))
    (WORK/'supply.json').write_text(json.dumps(dict(certificate=certificate, rows=results),indent=2)+'\n')
