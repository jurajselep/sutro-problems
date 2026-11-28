from seam import *

def regions(a, budget=5):
    pending = [frozenset([a])]
    seen = set(pending)
    while pending:
        region = pending.pop()
        yield region
        if len(region) >= budget:
            continue
        for parent in sorted(set().union(*(deps[i] for i in region)) - region):
            new = region | {parent}
            if new not in seen:
                seen.add(new)
                pending.append(new)

def pilot():
    for a,b in targets:
        for r in regions(a,2):
            if len(r)!=2:
                continue
            cut=a+1
            for shift in (1,2,3,5,8,13,21):
                if a+shift < b:
                    yield splice(identity,sorted(r),range(a+shift-1,a+shift+1)),sorted(r),(a,b),cut

if __name__ == '__main__':
    scan('delay-pilot',pilot())
