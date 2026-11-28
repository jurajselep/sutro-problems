"""Binary bounded variables and carry-save adder networks for signed integer rows."""
from encode import w,attempts,inventory,model,propagate,sparse
import sys,json,time
class Adder:
    def __init__(self,box):
        self.top=1;self.clauses=[[1]];self.gates={};self.bits=[];self.box=box
        for lo,hi in box:
            bits=[]
            for _ in range((hi-lo).bit_length()):self.top+=1;bits.append(self.top)
            self.bits.append(bits);self.le(bits,hi-lo)
    def clause(self,*lits):
        if 1 in lits or any(-x in lits for x in lits):return
        self.clauses.append(list(dict.fromkeys(x for x in lits if x!=-1)))
    def gate(self,kind,x,y):
        if kind=='xor':
            if x==y:return -1
            if x==-y:return 1
            if x==1:return -y
            if x==-1:return y
            if y==1:return -x
            if y==-1:return x
            if (x<0)!=(y<0):return -self.gate(kind,abs(x),abs(y))
            x,y=abs(x),abs(y)
        else:
            if x==y or y==1:return x
            if x==1:return y
            if x==-y or x==-1 or y==-1:return -1
        x,y=sorted([x,y]);key=kind,x,y
        if key in self.gates:return self.gates[key]
        self.top+=1;z=self.top;self.gates[key]=z
        if kind=='and':
            self.clause(-x,-y,z);self.clause(x,-z);self.clause(y,-z)
        else:
            for a,b,c in [(x,y,-z),(x,-y,z),(-x,y,z),(-x,-y,-z)]:self.clause(a,b,c)
        return z
    def le(self,bits,k):
        if k<0:self.clause();return
        if k>=2**len(bits)-1:return
        # For a candidate to exceed k, its most significant different bit must be a 1 where k has 0.
        prefix=[]
        for i in reversed(range(len(bits))):
            bit=bits[i]
            if k>>i&1:prefix.append(-bit)
            else:self.clause(*prefix,-bit)
    def add(self,heap):
        result=[]
        while heap:
            row=heap.pop(0);carry=[]
            while len(row)>=3:
                a=row.pop();b=row.pop();c=row.pop()
                v=self.gate('xor',a,b)
                row.insert(0,self.gate('xor',v,c))
                # Majority is the OR of two disjoint carries.
                carry.append(-self.gate('and',-self.gate('and',a,b),-self.gate('and',v,c)))
            if len(row)==2:
                a,b=row;carry.append(self.gate('and',a,b));row=[self.gate('xor',a,b)]
            result.append(row[0] if row else -1)
            if carry:
                if not heap:heap.append([])
                heap[0].extend(carry)
        return result
    def row(self,lo,hi,terms):
        base=0;heap=[]
        for j,a in sorted(terms.items()):
            base+=a*self.box[j][0]
            for b,x in enumerate(self.bits[j]):
                weight=abs(a)<<b
                if a<0:base-=weight;x=-x
                while len(heap)<weight.bit_length():heap.append([])
                for k in range(b,weight.bit_length()):
                    if weight>>k&1:heap[k].append(x)
        bits=self.add(heap)
        if lo is not None and lo==hi:
            target=lo-base
            if target<0 or target>=(1<<len(bits)):self.clause();return
            for i,x in enumerate(bits):self.clause(x if target>>i&1 else -x)
        else:
            if lo is not None:self.le([-x for x in bits],(1<<len(bits))-1-(lo-base))
            if hi is not None:self.le(bits,hi-base)
def main(tag):
    case=[36,51,0,1738,0,0,30,21,[]]
    rows,box,_=model(case,inventory(case),tag=='sym')
    if tag in ('sym','parity'):rows,box,_=propagate(sparse(rows),box,True)
    start=time.perf_counter();encoder=Adder(box)
    for lo,hi,r in rows:encoder.row(lo,hi,r)
    path=w/f'add-{tag}.cnf'
    with path.open('w') as f:
        print('p cnf',encoder.top,len(encoder.clauses),file=f)
        for clause in encoder.clauses:print(*clause,0,file=f)
    print(dict(tag=tag,variables=encoder.top,clauses=len(encoder.clauses),bytes=path.stat().st_size,seconds=time.perf_counter()-start))
if __name__=='__main__':main(sys.argv[1])
