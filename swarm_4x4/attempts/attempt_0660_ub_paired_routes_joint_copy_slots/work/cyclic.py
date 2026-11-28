"""Cyclically rotate the integer trilinear matrix-product identity."""
from functools import lru_cache

def transpose_linear(inputs,outputs,seeds):
    adj={}
    order=[]
    def visit(node):
        if node in adj:return
        adj[node]=[]
        if isinstance(node,tuple):
            visit(node[1]);visit(node[2])
        order.append(node)
    for y,seed in zip(outputs,seeds):
        visit(y)
        adj[y].append(seed)
    for v in reversed(order):
        terms=adj[v]
        assert terms
        sign=1 if any(s==1 for _,s in terms) else -1
        terms=sorted(terms,key=lambda pair:-sign*pair[1])
        result=terms[0][0]
        for term,s in terms[1:]:
            result=('add' if sign==s else 'sub',result,term)
        adj[v]=(result,sign)
        if isinstance(v,tuple):
            op,x,y=v
            adj[x].append((result,sign))
            adj[y].append((result,sign if op=='add' else -sign))
    return [adj[i] for i in inputs]

def rotate_template(cycle):
    a,b,c,d=('a','b','c','d')
    e,f,g,h=('e','f','g','h')
    s1=('add',c,d);s2=('sub',s1,a);s3=('sub',a,c);s4=('sub',b,s2)
    t1=('sub',f,e);t2=('sub',h,t1);t3=('sub',h,f);t4=('sub',t2,g)
    left=[a,b,s4,d,s1,s2,s3]
    right=[e,g,h,t4,t1,t2,t3]
    prod=[f'p{i}' for i in range(7)]
    p1,p2,p3,p4,p5,p6,p7=prod
    u2=('add',p1,p6);u3=('add',u2,p7);u4=('add',u2,p5)
    out=[('add',p1,p2),('add',u4,p3),('sub',u3,p4),('add',u3,p5)]
    if cycle==0:
        return out,prod,left,right
    transpose=(0,2,1,3)
    var='efgh' if cycle==1 else 'abcd'
    basis=[(var[i],1) for i in transpose]
    taps=transpose_linear(prod,out,basis)
    if cycle==1:
        mulleft=[substitute(x,dict(zip('efgh','abcd'))) for x in right]
        mulright=[expr for expr,_ in taps]
        seed=[(p,sign) for p,(_,sign) in zip(prod,taps)]
        newout=transpose_linear('abcd',left,seed)
    else:
        mulright=[substitute(x,dict(zip('abcd','efgh'))) for x in left]
        seed=[(p,sign) for p,(_,sign) in zip(prod,taps)]
        newout=transpose_linear('efgh',right,seed)
        mulleft=[expr for expr,_ in taps]
    assert all(sign==1 for _,sign in newout),newout
    return [newout[i][0] for i in transpose],prod,mulleft,mulright

def substitute(node,bindings):
    if not isinstance(node,tuple):return bindings[node]
    op,x,y=node
    return op,substitute(x,bindings),substitute(y,bindings)

@lru_cache(None)
def template(cycle):
    out,prod,left,right=rotate_template(cycle)
    return [substitute(y,dict(zip(prod,[('mul',x,y) for x,y in zip(left,right)]))) for y in out]

def identity(inputs,cycle):
    return [substitute(y,dict(zip('abcdefgh',inputs))) for y in template(cycle)]
