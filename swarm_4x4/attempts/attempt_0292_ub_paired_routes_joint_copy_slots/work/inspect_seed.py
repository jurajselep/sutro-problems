from pathlib import Path
import sys
sys.path.insert(0,str(next(Path('../../attempts').glob('attempt_0119*/work')).resolve()))
from coalesce import ea, pairs, graph

for filename in sys.argv[1:]:
 p, loc = ea.parse_ir_to_ssa(Path(filename).read_text())
 r,u = graph(p)
 _,b,e,w,*_ = ea.extract_liveness_and_cliques(p)
 print(filename,ea.verify_and_score_ir(Path(filename).read_text()))
 for a,c in pairs(p):
  print(r[a], [(v,loc[v],b[v],e[v],u[v]) for v in (a,c)])
