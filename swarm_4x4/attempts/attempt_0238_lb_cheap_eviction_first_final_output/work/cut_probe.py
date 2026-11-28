"""Two after-write cuts with exact output sets and independent tier budgets."""
from functools import cache
from itertools import combinations
from pathlib import Path
from collections import Counter

ROOT = Path(__file__).resolve().parents[1]
DI = [0,8,12,16,16,20,20,24,24,24,28,28,28,32,32,32,32]
CUTS = list(combinations(range(1,17),2))

@cache
def need(size, q, cap):
    return min(max(0, DI[max(0,size-e)]+e-cap-q)
               for e in range(min(size,cap+q)+1))

def best(q,cap):
    # Compress read positions into the 17 gaps between after-write cuts.
    histogram = Counter()
    witness = None
    from itertools import combinations_with_replacement
    for reads in combinations_with_replacement(range(17),q):
        cum = [sum(r<i for r in reads) for i in range(17)]
        score, cuts = max((max(0,DI[a]-cap)+need(b-a,cum[b]-cum[a],cap)
                          +need(16-b,q-cum[b],cap),(a,b)) for a,b in CUTS)
        histogram[score]+=1
        if witness is None or score<witness[0]:
            witness = (score, cuts, reads)
    return witness, sorted(histogram.items())

if __name__ == '__main__':
    rows = [tuple(map(int,line.split())) for line in
            (ROOT/'../attempt_0224_lb_cheap_eviction_first_final_output/work/selected448.txt').read_text().splitlines()]
    floors = {}
    for q in range(4):
        result = best(q,4)
        floors[q] = result[0][0]
        print('after-write floor',q,result,flush=True)
    print('rows surviving:',sum(row[3]+row[4]>=floors[row[5]] for row in rows),'/',len(rows))
