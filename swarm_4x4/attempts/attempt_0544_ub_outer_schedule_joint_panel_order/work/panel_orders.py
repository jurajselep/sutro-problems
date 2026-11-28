from seam import *
from itertools import permutations

def proposals():
    for s in (19,50):
        products=sorted(users[s])
        calls=[]
        for p in products:
            f,=users[p]
            branch=sorted({i for i in deps[p] if i in range(s+1,p) and ops[i].code=='copy'}|{p,f})
            calls.append(branch)
        start=s+1
        end=max(i for branch in calls for i in branch)+1
        for blocks in permutations(calls):
            region=[i for branch in blocks for i in branch]
            for a,b in targets:
                if a in region and b>=end:
                    # Include the common staging source as a vertex connecting
                    # all four branches of the region, fixed at its original cut.
                    yield splice(identity,[s]+region,range(s,end)),[s]+region,(a,b),a+1

if __name__=='__main__':
    scan('panel-orders',proposals(),1.5)
