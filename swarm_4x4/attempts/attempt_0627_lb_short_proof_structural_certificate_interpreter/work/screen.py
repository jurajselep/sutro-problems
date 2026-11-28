"""Independently screen attempts to remove or decrease a coefficient in a Farkas leaf."""
import ast
import json
import re
import time
from pathlib import Path
work=Path(__file__).resolve().parent
root=next(work.parents[1].glob('attempt_0604*'))/'candidate/lean/Matmul4x4/Proofs'
names='c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices'.split()
def row(raw):
    node=ast.parse(raw,mode='eval').body
    def linear(n):
        if isinstance(n,ast.Constant): return [0]*15+[n.value]
        if isinstance(n,ast.Name):return [int(x==n.id) for x in names]+[0]
        if isinstance(n,ast.UnaryOp):return [-v for v in linear(n.operand)]
        if isinstance(n.op,ast.Mult):return [ast.literal_eval(n.left)*v for v in linear(n.right)]
        sign=1 if isinstance(n.op,ast.Add) else -1
        return [a+sign*b for a,b in zip(linear(n.left),linear(n.right))]
    return tuple(linear(node))
allcuts=set()
for p in root.glob('*FamilyCase*.lean'):
    hs={}
    for line in p.read_text().splitlines():
        if line.startswith('theorem '): hs={}
        for key,expr in re.findall(r'\((\w+) : 0 ≤ ([^\)]+)\)',line): hs[key]=row(expr)
        m=re.search(r'have (branch\d+) : 0 ≤ (.+) := by',line)
        if m:hs[m[1]]=row(m[2])
        if 'have neg :=' not in line: continue
        raw=line.split('have neg :=')[1].replace('Int.add_nonneg','')
        raw=re.sub(r'\(Int.mul_nonneg \(show \(0:Int\) ≤ (\d+) by decide\) (\w+)\)',r'W\1_\2',raw)
        terms=[]
        for tok in re.findall(r'\w+',raw):
            m=re.fullmatch(r'W(\d+)_(\w+)',tok)
            coeff,key=(int(m[1]),m[2]) if m else (1,tok)
            terms.append((hs[key],coeff))
        allcuts.add(tuple(sorted(terms)))
# Coefficients form the last entry of each row in the transport format.
with (work/'cuts.txt').open('w') as out:
    for terms in sorted(allcuts):
        print(len(terms),file=out)
        for vec,coeff in terms: print(coeff,*vec,file=out)
print(len(allcuts),'unique normalized supports with original weights')
