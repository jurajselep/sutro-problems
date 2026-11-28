from pathlib import Path
p=Path(__file__).resolve().parent
s=(p/'basis.py').read_text().split("if __name__=='__main__':")[0]
s=s.replace('assert more==[4] and sp==0 and len(W)==15','assert all(k==4 for k in more) and more and len(W)==15')
s=s.replace('aa=sorted(aa);W=dict(zip(F,W))','if len(more)>1:aa=set(Q)\n    aa=sorted(aa);W=dict(zip(F,W))')
s=s.replace("bs={a:m.new_bool_var('') for a in aa};es={a:m.new_int_var(0,(W[a[0]]+1)//2,'') for a in aa}", """br=[{a:m.new_int_var(0,1 if sp==0 else 4,'') for a in aa} for k in more]
    bs={a:sum(t[a] for t in br) for a in aa}
    es={a:m.new_int_var(0,(W[a[0]]+4*len(br))//2,'') for a in aa}
    for t in br:m.add(sum(t.values())==4)""")
s=s.replace('m.add(sum(bs.values())==4);','')
s=s.replace('for a in aa:m.add(2*es[a]==ls.get(a,0)+sum(stubs[a])+bs[a])',"""for a in aa:
        m.add(2*es[a]==ls.get(a,0)+sum(stubs[a])+bs[a])
        for b in br:m.add(b[a]<=es[a])""")
s=s.replace('m.add(b<=1)','if sp==0:\n            for r in br:m.add(sum(z for a,z in r.items() if a[0]==t)<=1)')
a=s.index('        b=m.new_int_var(1,4')
b=s.index('        rank=sum',a)
s=s[:a]+'''        occupied=[];extra=[]
        for r in br:
            b=m.new_int_var(0,4,'');m.add(b==sum(z for a,z in r.items() if V[a[0]]&flag))
            seen=m.new_bool_var('');m.add(b>=seen);m.add(b<=4*seen)
            occupied.append(seen)
            if flag&ordinary:
                q=sum(z for a,z in r.items() if Q[a]&flag)
                m.add(q==2*m.new_int_var(0,2,'')+seen)
            if flag&n:
                exc=m.new_int_var(0,2,'');m.add_max_equality(exc,[0,b-2]);extra.append(exc)
        total=res[f]+sum(occupied)
        if flag&h:m.add(total>=34)
        else:m.add(total==32+int(bool(n&flag)))
'''+s[b:]
s=s.replace("            excess=m.new_int_var(0,2,'');m.add_max_equality(excess,[0,b-2])","            excess=sum(extra)")
s+= """
if __name__=='__main__':
    for c,ss in map(json.loads,(work/'near-survive.jsonl').read_text().splitlines()):
        if not c[-1] or c[-1]==[4] and c[5]==0:continue
        assert len(ss)==1
        r=solve(c,*ss[0],5,1)
        with (work/'general.jsonl').open('a') as out:out.write(json.dumps(r)+'\\n')
        print(c[3:6],r['status'],r['seconds'],flush=True)
"""
(p/'general.py').write_text(s)
