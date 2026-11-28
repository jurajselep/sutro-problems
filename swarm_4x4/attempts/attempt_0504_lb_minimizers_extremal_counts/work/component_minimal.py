import runpy, pathlib
from z3 import *
a=pathlib.Path(__file__).resolve().parents[2]
j=runpy.run_path(str(next(a.glob("attempt_0439_*/work/peer_arithmetic.py"))))
globals().update({k:j[k] for k in ("vs", "c","n0","n1","n4","m","q","t","p","q1","e","r","d","H","g","D")})
clean,mix=Ints("clean mix")
S=4+m+n0
facts={k:v for k,v in j['constraints'].items() if k not in {'new','overlap'}}
facts['overlap']=Or(q>=3,And(q==2,92<=3*n4+m),And(q==1,95<=3*n4+m),And(q==0,96<=3*n4+m))
facts.update({
 'cleanRaw':32+2*D + mix <= clean+2*(S+d),
 'cleanMaskZero':Or(mix>0,32+2*D<=clean+2*S),
 'cleanMaskOne':Or(mix!=1,32+2*D+mix<=clean+2*(S+1)),
 'cleanMaskTwo':Or(mix!=2,32+2*D+mix<=clean+2*(S+3)),
 'cleanBase':480+5*clean<=4*D+8*p,
 'cleanVis':Or(And(p>=39,4*p>=152+3*clean+(clean+3)/4),485+5*clean<=4*D+8*p),
})
facts["component"] = 6*(32+D) <= 6*(S+d)+2*clean+2*p
keys=["hc1","hc4","he","hspill","hreserve0","hreserve1","hcap","hI","hl9",
      "hv4","hv9","hvc9","overlap","finals","cleanRaw","cleanVis","component"]
facts={k:facts[k] for k in keys}
for P,C,V in [(37,0,48),(38,0,46)]:
  def status(keys,ex=None):
    s=Solver(); s.add(p==P,c==C,D==V,*(v>=0 for v in (*vs, clean,mix)), *(facts[k] for k in keys))
    if ex is not None: s.add(clean<=ex)
    if s.check()==sat: return s.model()
  for ex in [None, C, 2]:
    ks=list(facts)
    w=status(ks,ex)
    if w is not None:
      print(P,C,V,ex,'survives',w); continue
    for k in ks[:]:
      if status([x for x in ks if x != k],ex) is None: ks.remove(k)
    print(P,C,V,ex,ks)
