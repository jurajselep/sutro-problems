"""Exact 5-to-4 dimensional analogue of the single-defect transport step."""
import json,sys
from itertools import combinations
from pathlib import Path
from verify import rank,components,parity
w=Path(__file__).resolve().parent

def inverse(rows):
    n=len(rows);packed=[v|(1<<(n+i)) for i,v in enumerate(rows)]
    for c in range(n):
        piv=next((j for j in range(c,n) if packed[j]>>c&1),None)
        if piv is None:return None
        packed[c],packed[piv]=packed[piv],packed[c]
        for j in range(n):
            if j!=c and packed[j]>>c&1:packed[j]^=packed[c]
    return [v>>n for v in packed]

def times(mat,vec):
    return sum(parity(v&vec)<<i for i,v in enumerate(mat))

def cols(mat,n):
    return [sum(((row>>j)&1)<<i for i,row in enumerate(mat)) for j in range(n)]

def run():
    n=5; ms=0;forced=0;singular_exceptions=0;graphs=0
    # Every full-rank map from F2^5 onto dimension four, up to left GL(4),
    # is represented by one of the 31 possible nonzero kernel vectors.
    projections=[]
    for z in range(1,1<<n):
        pivot=z.bit_length()-1
        X=[1<<i | (((z>>i)&1)<<pivot) for i in range(n) if i!=pivot]
        assert rank(X)==4 and times(X,z)==0
        projections.append((X,cols(X,n)))
    edges=list(combinations(range(n),2))
    for mask in range(1<<len(edges)):
        A=[0]*n
        for j,(a,b) in enumerate(edges):
            if mask>>j&1:A[a]^=1<<b;A[b]^=1<<a
        if rank(A)!=4:continue
        graphs+=1
        singular,=[g for g in components(A) if rank(A[v] for v in g)<len(g)]
        for X,xcols in projections:
            # Symmetric A, so XAX^T[i,j] is dot(A*X[i],X[j]).
            omega=[times(X,times(A,x)) for x in X]; inv=inverse(omega)
            if inv is None:continue
            ms+=1
            def B(v):
                e=times(inv,times(X,v))
                xt=sum(parity(e&x)<<i for i,x in enumerate(xcols))
                return times(A,xt)
            assert all(B(column)==column for column in A)
            failed=[]
            for u,adjacent in enumerate(A):
                if adjacent.bit_count()!=1:continue
                v=adjacent.bit_length()-1
                pairing=parity(xcols[v]&times(inv,xcols[u]))
                if rank(A+[1<<u])==4:
                    forced+=1;assert pairing==1
                if pairing==0:
                    failed.append(u);assert u in singular
            assert len(failed)<=2+sum(max(0,neighbors.bit_count()-2) for neighbors in A)
            singular_exceptions+=len(failed)
    return dict(nullity_one_graphs=graphs,quotient_kernel_choices=31,
                invertible_compressions=ms,all_image_columns_fixed=5*ms,
                forced_leaf_pairings=forced,observed_exceptional_leaf_events=singular_exceptions)
if __name__=='__main__':
    r=run();(w/'compression.json').write_text(json.dumps(r,indent=2)+'\n');print(r)
