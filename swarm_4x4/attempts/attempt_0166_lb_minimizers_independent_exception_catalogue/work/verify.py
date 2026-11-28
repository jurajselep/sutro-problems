"""Independent finite relaxation and adversarial checks. Python standard library only."""
from collections import Counter
from functools import reduce
from itertools import combinations,combinations_with_replacement,product
from pathlib import Path
from operator import xor
import hashlib,json,random,re,time
w=Path(__file__).resolve().parent
characters=tuple(range(1,16))

def parity(x):return x.bit_count()%2

def field_product(a,b):
    unred=reduce(xor,(a<<j for j in range(4) if b>>j&1),0)
    while unred.bit_length()>4:
        unred ^= 0b10011 << (unred.bit_length()-5)
    return unred

inv={f:next(g for g in characters if field_product(f,g)==1) for f in characters}
def packed(fs):return sum(1<<f for f in fs)
universe=packed(characters)
tagbits={t:packed(f for f in characters if parity(f&t)) for t in range(16)}
# For a fixed leaf vector and its fixed neighbor, the coefficient of the inverse
# form is one of the 16 linear functionals on the inverse-field word.
obstructions={t:tuple(tagbits[t]&~packed(f for f in characters if parity(inv[f]&ell))
                      for ell in range(16)) for t in range(16)}

def matrices():
    path=next(w.parents[1].glob('attempt_0144*/candidate/lean/Matmul4x4/Proofs/LeafCharacterInverses.lean'))
    source=path.read_text()
    def words(name):
        block=source.split('private def '+name+' : Array (Array Nat) := #[',1)[1].split('\nprivate def',1)[0]
        data=[list(map(int,re.findall(r'\d+',r))) for r in re.findall(r'#\[([\d, ]+)\]',block)]
        assert len(data)==16 and all(len(row)==32 for row in data)
        return data
    forms,columns=words('formRows'),words('inverseCols')
    basis=tuple(inv[1<<i] for i in range(4))
    for f in characters:
        for i,j in product(range(32),repeat=2):
            assert parity(forms[f][i]&columns[f][j])==int(i==j)
            # Each inverse-matrix entry is a linear function of the inverse
            # parameter. Bilinearity now implies this for arbitrary 32-bit
            # endpoint x,y by adding their selected basis-entry functions.
            val=reduce(xor,((columns[basis[k]][j]>>i)&1 for k in range(4) if inv[f]>>k&1),0)
            assert val==(columns[f][j]>>i)&1
    mins=Counter(min(m.bit_count() for m in obstructions[t]) for t in characters)
    assert mins=={2:15}
    return {'gf_modulus':'x^4+x+1','inverse_order':[inv[f] for f in characters],
            'field_basis_inverse_entry_checks':15*32*32,'matrix_inverse_product_checks':15*32*32,
            'minimum_exceptions_per_nonzero_leaf':dict(mins),'lean_table_sha256':hashlib.sha256(path.read_bytes()).hexdigest()}

def part(total,limit):
    """All integer partitions of total in nonincreasing order, without degree penalties."""
    if total==0:
        yield ()
    else:
        for n in range(min(limit,total),0,-1):
            for tail in part(total-n,n):yield (n,)+tail

def degree_profiles(p,d,c):
    # Start every physical vertex with one incident edge-end, then partition
    # the remaining 2P-D ends between up to D vertices. Loops use two ends.
    for extra in part(2*p-d,2*p-d):
        if len(extra)>d:continue
        counts=Counter(1+n for n in extra);counts[1]+=d-len(extra)
        if sum(n for k,n in counts.items() if k>=4)<c:continue
        assert sum(counts.values())==d and sum(k*n for k,n in counts.items())==2*p
        maximum=sum(n*(16-2**(4-min(k,4))) for k,n in counts.items())
        if maximum>=480:yield counts,maximum-480

def catalog(M):
    eligible=tuple(t for t in characters if any((fail&~M)==0 for fail in obstructions[t]))
    orthogonal=tuple(f for f in characters if not any(parity(f&t) for t in eligible))
    tested=packed(f for f in characters if sum(parity(f&t) for t in eligible)==2)
    single=max(((tagbits[t]&tested).bit_count() for t in eligible),default=0)
    pair=max(((tagbits[t]|tagbits[s])&tested).bit_count() for t,s in combinations_with_replacement(range(16),2))
    # Number of hits on the nonzero annihilator by each possible physical leaf
    # tag; enumerate explicitly rather than (a+1)/2 from the Rust accounting.
    hit_counts=[sum(parity(f&t) for f in orthogonal) for t in range(16)]
    if orthogonal:
        assert set(hit_counts)=={0,(len(orthogonal)+1)//2}
    return eligible,orthogonal,max(hit_counts),tested.bit_count(),single,pair

def solve(p,d,c):
    queried=Counter(); reasons=Counter(); profile_count=0; surviving=[]
    for counts,extra in degree_profiles(p,d,c):
        profile_count+=1
        leaves=counts[1]; others=d-leaves
        profile=tuple(sorted(counts.items()))
        for h in range(extra//2+1):
            for heavy in combinations(characters,h):
                mask=packed(heavy)
                good,ann,ann_max,cut_size,max_leaf,max_pair=CACHE[mask]
                for singles in range(min(15-h,extra-2*h)+1):
                    queried[h]+=1
                    waste=extra-2*h-singles
                    zero_leaves=min(leaves,waste//8)
                    # For a size-33 character only the one singular graph
                    # component can have exceptions. A connected graph with
                    # every degree <=2 contributes at most 2 leaves.
                    capacity=2*singles
                    for k,n in counts.items():
                        if k<3:continue
                        if k==4 and waste==0:
                            # Degree four has full tag rank and all four tags
                            # are visible at precisely one of 15 characters.
                            cap=2*min(1,singles)+max(0,singles-1)
                        else:cap=(k-2)*singles
                        capacity+=n*cap
                    demand=(leaves-zero_leaves)*max(0,2-h)
                    if capacity<demand:
                        reasons['each_leaf_needs_two_exceptions']+=1;continue
                    if ann and (32-others)*len(ann)>capacity*ann_max:
                        reasons['annihilator_demand']+=1;continue
                    if singles==0 and max(counts)<=2 and 32*cut_size>leaves*max_leaf+others*max_pair:
                        reasons['weighted_rank_cut']+=1;continue
                    surviving.append((profile,heavy,singles))
    sample=surviving[0] if surviving else None
    return dict(P=p,D=d,c=c,profiles=profile_count,configurations=sum(queried.values()),
                configurations_by_major_count=queried,rejected=reasons,survivors=len(surviving),first=sample)

def rank(mat):
    pivots={}
    for v in mat:
        while v:
            k=v.bit_length()
            if k in pivots:v^=pivots[k]
            else:pivots[k]=v;break
    return len(pivots)

def components(A):
    available=set(range(len(A)));result=[]
    while available:
        v=available.pop();stack=[v];group=[v]
        while stack:
            idx=stack.pop()
            for u in list(available):
                if A[idx]>>u&1:available.remove(u);stack.append(u);group.append(u)
        result.append(group)
    return result

def graph_check(n,ends):
    A=[0]*n;physical=[0]*n
    for u,v in ends:
        physical[u]+=1;physical[v]+=1
        A[u]^=1<<v;A[v]^=1<<u
    assert rank(A)%2==0
    if rank(A)!=n-1:return False
    groups=components(A)
    singular=[g for g in groups if rank(A[v] for v in g)<len(g)]
    assert len(singular)==1
    g=singular[0]
    exceptions={i for i in range(n) if physical[i]==1 and rank(A+[1<<i])>n-1}
    assert exceptions<=set(g)
    assert len(exceptions)<=2+sum(max(physical[i]-2,0) for i in range(n))
    for i in range(n):
        if physical[i]==1:assert A[i].bit_count()==1
    return True

def sanity():
    # All 5-vertex parity graphs and adversarial random multigraphs with loops,
    # parallel edges, degree-one leaves and isolated-but-counted vertices.
    edges=list(combinations(range(5),2))
    count=0
    for on in range(1<<len(edges)):
        count+=graph_check(5,[e for i,e in enumerate(edges) if on>>i&1])
    rng=random.Random(166);sample=6000;hits=0
    for _ in range(sample):
        n=rng.choice((5,7,9));ends=[(rng.randrange(n),rng.randrange(n)) for i in range(rng.randint(n-1,3*n))]
        hits+=graph_check(n,ends)
    # Every full-rank four-tag list has exactly one all-four character.
    independent=0
    for tags in combinations(characters,4):
        if rank(tags)==4:
            assert sum(all(parity(f&t) for t in tags) for f in characters)==1
            independent+=1
    return dict(all_five_vertex_graphs=1024,five_vertex_nullity_one=count,
                sampled_multigraphs=sample,sampled_nullity_one=hits,independent_four_tag_sets=independent)

if __name__=='__main__':
    now=time.monotonic()
    CACHE={packed(x):catalog(packed(x)) for n in range(5) for x in combinations(characters,n)}
    cases=[(36,50,0),(36,51,1),(37,50,2),(38,48,2),(40,43,2),(38,45,0),(38,46,0)]
    report={'matrix_checks':matrices(),'graph_checks':sanity(),'cases':[solve(*q) for q in cases]}
    report['seconds']=round(time.monotonic()-now,3)
    (w/'replay.json').write_text(json.dumps(report,indent=2)+'\n')
    for q in report['cases']:print(q['P'],q['D'],q['c'],q['profiles'],q['configurations'],q['survivors'])
