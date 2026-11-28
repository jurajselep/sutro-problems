"""Join cap-448 endpoint profiles to the four-cell trace counters."""
import itertools
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ATTEMPTS = HERE.parents[1]
profile_src = next(ATTEMPTS.glob('attempt_0203_*/candidate/lean/Matmul4x4/Proofs/Cap448Profiles.lean'))
profile_text = profile_src.read_text().split('def possibilities : List Profile := [',1)[1].split(']',1)[0]
profiles = [tuple(map(int, re.findall(r'\d+', x))) for x in profile_text.splitlines() if '(' in x]
assert len(profiles) == 45
FIRST = next(ATTEMPTS.glob('attempt_0237_*/work/frontier448.txt'))
frontier = [(int(head.split()[0]),int(head.split()[1]),tuple(map(int, row.split())))
            for head,row in (line.split('|') for line in FIRST.read_text().splitlines())]

def admits(row, distinct, profile, component=False):
    c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d = row
    _,_,_,branch,zeros,major,near = profile
    supply = 4+m4+n0
    for clean,mixed in itertools.product(range(branch//2+1), range(n0+1)):
        if 480+2*major+near+2*branch+clean+8*zeros > 4*distinct+8*p:
            continue
        if (p<=38 or 4*p<152+3*clean+(clean+3)//4) and 485+5*clean > 4*distinct+8*p:
            continue
        if 32+2*distinct+mixed > clean+2*(supply+d):
            continue
        if mixed==0 and 32+2*distinct > clean+2*supply:
            continue
        if component and 6*(32+distinct) > 6*(supply+d)+2*clean+2*p:
            continue
        return clean,mixed
    return None

def main():
    pairs = [(index,distinct,row,prof) for index,distinct,row in frontier for prof in profiles
             if (row[7],row[0],distinct)==prof[:3]]
    parity = [pair for pair in pairs if pair[3] != (40,2,44,4,0,2,2)]
    joined = [(i,D,row,prof,w) for i,D,row,prof in parity if (w:=admits(row,D,prof)) is not None]
    conditional = [entry for entry in joined if admits(*entry[2:3],entry[1],entry[3],True) is not None]
    for name, items in [('profile',pairs),('parity',parity),('exact-clean arrival',joined),
                        ('conditional component',conditional)]:
        print(name, 'pairs',len(items),'rows',len({x[0] for x in items}),
              'profiles',len({x[3] for x in items}))
    for i in sorted({x[0] for x in joined}):
        print('survivor', i, next(x for x in joined if x[0]==i))
    (HERE/'joint_survivors.txt').write_text('\n'.join(map(str,joined))+'\n')

if __name__=='__main__':
    main()
