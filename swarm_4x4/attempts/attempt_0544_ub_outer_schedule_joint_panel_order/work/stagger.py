from delay import *
from itertools import product

def proposals():
    rng = random.Random(544)
    for limit in (4,8,18):
        batch = []
        for a,b in targets:
            for r in regions(a,3):
                if len(r) != 2:
                    continue
                p, = r-{a}
                if a-p > 18:
                    continue
                for dp,da in product(range(1,limit+1), repeat=2):
                    if max(dp,da)<= (0 if limit==4 else 4 if limit==8 else 8):
                        continue
                    if not p+dp < a+da < b or p+dp < a:
                        continue
                    batch.append((splice(identity,[p,a],[p+dp,a+da]),[p,a],(a,b),a+1))
        rng.shuffle(batch)
        yield from batch

if __name__=='__main__':
    scan('stagger',proposals(),.8)
