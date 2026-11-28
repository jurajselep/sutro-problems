from probe import *
import json

# MixedSupply.hall_cover uses the same global pure-ADD/SUB and injection counters
# for every S. Retain the raw and mask charges at the three higher tiers.
mixed_rows=[]
for s in (4,9,16,25):
    M=m if s==4 else ms[s]
    supply=s+M+n0
    mixed_rows += [2*D+add_slots+mixed <= 2*(supply+d)]
    mixed_rows += [Or(mixed!=i,2*D+add_slots+mixed<=2*(supply+2**i-1)) for i in range(10)]

def score_rows(model, prof, limit=500):
    found=[]
    while model.check()==sat:
        mm=model.model()
        vals=[mm.eval(v).as_long() for v in prior['counter_vars']]
        found.append(vals)
        model.add(Or(*(v!=value for v,value in zip(prior['counter_vars'],vals))))
        assert len(found)<=limit
    return found

def setup(prof, cap, raw_tiers, mixed_tiers, segments=False):
    slv=solver(prof,cap,raw_tiers)
    slv.add(H==122,g==0)
    if mixed_tiers:
        slv.add(*mixed_rows)
    if segments:
        slv.add(*two_seg)
    return slv

def add_rounded(slv, prof):
    products, _, directions, *_ = prof
    threshold = (645+6*directions-8*products+9)//10
    slv.add(n0+m+d+4 >= threshold,
            n0+r+c+d >= threshold+22,
            n0+r16+c+d >= threshold+1,
            n0+r25+c+d+18 >= threshold)


if __name__=='__main__':
    result={}
    for label, raw_tiers,mixed_tiers,rounded,segments in [
        ('projected',False,False,False,False),('rounded',False,False,True,False),
        ('expanded',True,False,False,False),('mixed',True,True,True,False),
        ('segments',True,True,True,True),
    ]:
        result[label]=[]
        for i,prof in enumerate(prior['profiles']):
            lower=setup(prof,447,raw_tiers,mixed_tiers,segments)
            cap=setup(prof,448,raw_tiers,mixed_tiers,segments)
            if rounded:
                add_rounded(lower,prof)
                add_rounded(cap,prof)
            below=lower.check()
            assert below==unsat
            vals=score_rows(cap,prof)
            assert vals
            print(label,i,'447',below,'448 SAT projected tuples',len(vals),flush=True)
            result[label].append(sorted(vals))
    (WORK/'census.json').write_text(json.dumps(result,indent=2)+'\n')
    for i,prof in enumerate(prior['profiles']):
        slv=setup(prof,448,True,True,True)
        add_rounded(slv,prof)
        assert slv.check()==sat
        tested=(clean==0,mixed==0,add_slots==32,d==0,r16==20,r25==10)
        print('forced in profile',i,[str(a) for a in tested if slv.check(Not(a))==unsat])
        for S in (9,16,25):
            reachable=[k for k in range(16) if slv.check(ms[S]==k)==sat]
            assert reachable and slv.check(ms[S]>=16)==unsat
            print('tier',S,'pure multiply reads',reachable)
