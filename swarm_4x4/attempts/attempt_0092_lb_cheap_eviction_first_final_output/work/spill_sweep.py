from itertools import combinations, combinations_with_replacement
D = [0,8,12,16,16,20,20,24,24,24,28,28,28,32,32,32,32]
def need(outputs, slots, imports):
    return min(max(0, D[max(0,outputs-q)] + q-slots-imports)
               for q in range(slots+imports+1))
pairs=list(combinations(range(1,17),2))
def bound(p,i,j):
    q2=sum(2*i<=x<2*j for x in p)
    q3=sum(2*j<=x for x in p)
    return D[i]-4+need(j-i+1-(2*j in p),4,q2)+need(17-j,4,q3)
for Q in range(3):
    cases=list(combinations_with_replacement(range(1,34),Q))
    print(Q, min((max((bound(p,i,j),i,j) for i,j in pairs),p) for p in cases))
    todo=set(cases)
    chosen=[]
    floor=min(max(bound(p,i,j) for i,j in pairs) for p in cases)
    while todo:
        best=max(pairs,key=lambda pair:sum(bound(p,*pair)>=floor for p in todo))
        todo={p for p in todo if bound(p,*best)<floor}
        chosen.append(best)
    print('covers optimal lower bound',chosen)
