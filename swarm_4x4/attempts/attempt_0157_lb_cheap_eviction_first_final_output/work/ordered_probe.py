from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import cache
from pathlib import Path
from subprocess import check_output

from probe import DIM, need

pairs = list(combinations(range(1,17),2))
# There are 33 read slots. Even slots are open gaps and odd slots are
# the permanent-output instructions, ordered from first to sixteenth.
def scores(q):
    @cache
    def minimum(n,r): return need(n,r)
    worst = None
    witness = None
    hist = Counter()
    for reads in combinations_with_replacement(range(33),q):
        qr = [0]*33
        for i in reads: qr[i]+=1
        cum=[0]
        for r in qr: cum.append(cum[-1]+r)
        cuts=[(i,2*i-1,i-(qr[2*i-1]>0),i-1) for i in range(1,17)]
        # a before-write cut can include the boundary output only when its
        # quadratic sources are cheap. An after-write cut pays its reads.
        cuts += [(i,2*i,i,i) for i in range(1,17)]
        best=0
        for a,ca,oa,la in cuts:
            first=max(0,DIM[a]-4)
            for b,cb,ob,lb in cuts:
                if a>=b: continue
                score=first+minimum(ob-la,cum[cb]-cum[ca])+minimum(16-lb,q-cum[cb])
                best=max(best,score)
        hist[best]+=1
        if worst is None or best<worst:
            worst,witness=best,reads
    return worst,witness,hist

if __name__=='__main__':
    for q in range(4):
        print(q,scores(q),flush=True)
