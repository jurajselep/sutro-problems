from pathlib import Path
import runpy
from z3 import *
g=runpy.run_path(str(Path(__file__).with_name("joint_probe.py")))
globals().update({k:g[k] for k in ("vs", "p", "c", "D","A","clean","mixed","supply","d","r16","r25","base","H","r","n0","n1","n4","m","q","e","t","q1")})
prior=g["prior"]
base={}
for k in ("hc1","hc4","he","hspill","hreserve0","hreserve1","hcap","hl9","hv4","hv9","hvc9","finals","hr9"):
  base[k]=prior["constraints"][k]
base.update(overlap=Or(q>=3,96<=3*n4+m+q+2*If(q>=1,q-1,0)),
            hall=122<=H, clean=485+5*clean<=4*D+8*p,
            touch=32<=clean+A, raw=2*D+A+mixed<=2*(supply+d),
            mask=And(*(Or(mixed!=k,2*D+A+mixed<=2*(supply+2**k-1)) for k in range(8))))
for P,V in [(37,48),(38,46)]:
  # No parity premise is needed for the conditional component deficit.
  case = [p==P,D==V,c==0]
  bad = 6*(32+D)<=6*(supply+d)+2*clean+2*p
  def chk(keys):
    s=Solver();s.add(*(v>=0 for v in (*vs,A,clean,mixed)), *case,bad,*(base[k] for k in keys))
    return s.check()
  keys=list(base)
  assert chk(keys)==unsat
  for k in keys[:]:
    if chk([x for x in keys if x!=k])==unsat: keys.remove(k)
  print(P,V,keys)
