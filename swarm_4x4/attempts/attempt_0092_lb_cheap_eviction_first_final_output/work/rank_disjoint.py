from itertools import combinations, product
D = [0,8,12,16,16,20,20,24,24,24,28,28,28,32,32,32,32]
def need(outputs, slots, imports):
    return min(max(0, D[max(0,outputs-q)] + q-slots-imports)
               for q in range(slots+imports+1))
for S, Q in product([4,9,16,25],range(3)):
    for cheap in ([3,4] if S==4 else [0, min(16,S)]):
        scores=[]
        for i,j in combinations(range(1,17),2):
            # Cuts before the two permanent writes. Each endpoint is nonmultiplicative,
            # so it can also be represented in the preceding interval when its reads
            # are already available. This optimistic overlap is a stress test only.
            best=1000
            for c1 in range(min(cheap,i-1)+1):
                for c2 in range(c1,min(cheap,j-1,c1+(j-i))+1):
                    if cheap-c2>17-j: continue
                    for q2 in range(Q+1):
                        q3=Q-q2
                        score=max(0,D[i-1]-S)+need(j-i,S-c1,q2)+need(17-j,S-c2,q3)
                        best=min(best, score)
            scores.append((best,i,j))
        print(S,Q,cheap, sorted(scores,reverse=True)[:8])
