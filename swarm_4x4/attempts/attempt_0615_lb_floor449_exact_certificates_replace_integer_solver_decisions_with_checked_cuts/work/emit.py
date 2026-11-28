"""Emit kernel proofs of linear certificate leaves using original, unscaled model rows."""
from exact import *
out=work/'lean/Matmul4x4/Proofs'
def tree(xs,fn,empty='0'):
    if not xs:return empty
    if len(xs)==1:return xs[0]
    m=len(xs)//2
    return fn(tree(xs[:m],fn),tree(xs[m:],fn))
def linear(vals):
    return tree(vals,lambda a,b:'('+a+'+'+b+')')
def mul(a,b):
    return b if a==1 else str(a)+'*'+b
def gen_leaf(case,system,cut,name):
    rows,box,roles=system
    constraints=[];sums=defaultdict(int);weighted=[]
    for i,w in cut:
        lo,hi,co=rows[i];sg=1 if w>0 else -1
        rhs=lo if sg>0 else -hi
        left=[str(rhs)] if rhs>0 else []
        right=[str(-rhs)] if rhs<0 else []
        for j,v in co.items():
            k=sg*v;sums[j]+=v*w
            if k<0:left.append(mul(-k,f'x {j}'))
            if k>0:right.append(mul(k,f'x {j}'))
        label=f'h{i}';constraints.append((label,linear(left)+' ≤ '+linear(right)))
        weighted.append(label if abs(w)==1 else f'(Nat.mul_le_mul_left {abs(w)} {label})')
    for j,v in sums.items():
        if v==0:continue
        lo,hi=box[j];label=f'b{j}'
        if v>0:
            constraints.append((label,f'x {j} ≤ {hi}'))
        elif lo>0:
            constraints.append((label,f'{lo} ≤ x {j}'))
        else:continue
        weighted.append(label if abs(v)==1 else f'(Nat.mul_le_mul_left {abs(v)} {label})')
    summ=tree(weighted,lambda a,b:f'(Nat.add_le_add {a} {b})')
    return f'theorem {name} (x : Nat → Nat)\n'+''.join('    ('+k+' : '+v+')\n' for k,v in constraints)+'    : False := by\n  have combined := '+summ+'\n  clear '+' '.join(k for k,v in constraints)+'\n  omega\n'
def produce(count):
    spectra={str(c):s[0] for c,s in map(json.loads,(prior/'near-survive.jsonl').read_text().splitlines())}
    cases=sorted(map(json.loads,(work/'proofs-root.jsonl').read_text().splitlines()),key=lambda y:len(y['proof']['cut']))
    modules=[]
    for z in cases[:count]:
        c=z['case'];h,n=c[3:5];name=f'EndpointDual{h}x{n}'
        system=data(c,spectra[str(c)])
        text=gen_leaf(c,system,z['proof']['cut'],'impossible')
        (out/(name+'.lean')).write_text('namespace Matmul4x4.Proofs.'+name+'\nset_option maxRecDepth 32000\nset_option maxHeartbeats 8000000\n'+text+'\n#print axioms impossible\nend Matmul4x4.Proofs.'+name+'\n')
        modules.append(name)
    (work/'modules.txt').write_text('\n'.join(modules)+'\n')
if __name__=='__main__':produce(int(sys.argv[1]))
