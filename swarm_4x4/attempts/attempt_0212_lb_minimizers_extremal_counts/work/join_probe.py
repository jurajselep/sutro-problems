from collections import Counter
from pathlib import Path

families447 = {(36,0,50), (36,1,51), (37,2,50), (38,2,48), (40,2,43)}

def lift(path, families, compress):
    scalar = Counter()
    pairs = Counter()
    for line in Path(path).read_text().splitlines():
        c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d = map(int,line.split())
        g = (c+3)//4
        h = max(120+c+g, 121 if p < 40 else 120)
        if p <= 38 or 4*p < 152+3*c+g:
            h = max(h,122+c+c//4)
        if h > min(n1+m4+2*p+d+4, c+n1+2*p+r9+d-22,
                   (c+n0+4*p+r9+2*d+10)//2,
                   (c+2*n0+2*m4+4*p+2*d-24)//2,
                   (3*c+2*n0+4*p+2*r9+2*d-76)//2,
                   (c+n0+2*m4+t0+2*p-88)//2):
            continue
        if 2*h+29 > m4+t0+2*p and 2*h > n0+m4+4*p+36:
            continue
        if 2*h+55 > c+t0+2*p+r9 and 2*h > c+n0+4*p+r9+10:
            continue
        cap4 = n1+m4+d+4 - (3 if compress and n4<28 else 0)
        lifts = set()
        for n9 in range(max(0,23-c),min(n4,r9-8)+1):
            m9 = min(m4, r9-8-n9)
            cap9 = 9+m9+n1+d - (3 if compress and n9<23 else 0)
            lo = h-2*p
            hi = min(cap4,cap9,(c+n0+r9+2*d+10)//2)
            for directions in range(lo,hi+1):
                family = (p,c,directions)
                if families is None or family in families:
                    lifts.add(family)
        pairs.update(lifts)
        scalar.update({(p,c) for p,c,_ in lifts})
    return sum(scalar.values()),dict(sorted(pairs.items()))

def physical_profiles(products, frequent, directions):
    """Enumerate the scalar failure budgets on the same endpoint family."""
    surplus = 4*directions + 8*products - 480 - frequent
    for branched in range(2*frequent, surplus//2+1):
        nonleaves = 2*products-directions-branched
        if nonleaves < 0:
            continue
        remaining = surplus - 2*branched
        for zero in range(min(directions-nonleaves,remaining//8)+1):
            budget = remaining - 8*zero
            for high in range(budget//2+1):
                for near in range(budget-2*high+1):
                    upper = (2+branched)*near
                    if 2*high+near == budget and near > 0:
                        upper -= frequent*(near-1)
                    minimum = (directions-nonleaves-zero)*max(2-high,0)
                    for failed in range(minimum,upper+1):
                        if high == 2 and 224 > 7*nonleaves+4*failed:
                            continue
                        if high == 3 and 32 > nonleaves+failed:
                            continue
                        if (high == 4 and near == 0 and branched == 0
                            and nonleaves < 32
                            and 4*(directions-nonleaves)+9*nonleaves < 320):
                            continue
                        yield nonleaves,branched,zero,high,near,failed

def main():
    import json
    import sys

    for compressed in (False, True):
        result = lift('work/base.rows', None, compressed)
        print('447', compressed, result)
        expected = {(36,0,50)} if compressed else families447
        assert result[0] == (10 if compressed else 23) and set(result[1]) == expected
    for family, count in lift('work/base.rows', None, True)[1].items():
        profiles = list(physical_profiles(*family))
        print('physical 447', family, 'read rows', count, 'profiles', len(profiles))
        assert not profiles

    if len(sys.argv) > 1:
        profiles448 = json.loads(Path(sys.argv[1]).read_text())
        families448 = {tuple(profile[:3]) for profile in profiles448}
        for compressed in (False, True):
            print('448', compressed, lift('work/base448.rows', families448, compressed))
        kept = lift('work/base448.rows', families448, True)[1]
        kept_profiles = [profile for profile in profiles448 if tuple(profile[:3]) in kept]
        print('448 peer profiles after compression', len(kept_profiles))
        assert len(kept_profiles) == 24


if __name__ == '__main__':
    main()
