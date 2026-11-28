import ast
from probe import *
for label in sys.argv[1:]:
 r=ast.literal_eval(Path(f'work/{label}.recipe').read_text())
 s,l=ea.parse_ir_to_ssa(Path(r['seed']).read_text())
 old={o.dest:o for o in s.ops}
 raw=[ea.SSAOp(k,v,rs) for v,k,rs in r['schedule']]
 b,e=lives(s.ops,s.outputs)
 bb,ee=lives(raw,s.outputs)
 print(label,{k:v for k,v in r.items() if k!='schedule'})
 print('intervals',[(v,l[v],b[v],e[v],bb.get(v),ee.get(v)) for v in (*r['pair'],*(v for v,a in r['hits']))])
 print('moved',[(o.dest,o.code,o.srcs,b[o.dest],bb[o.dest]) for o in raw if b[o.dest]!=bb[o.dest] and b[o.dest]-1!=bb[o.dest]][:30])
 print('area',[(o.dest,o.code,o.srcs,bb[o.dest],ee[o.dest]) for o in raw if bb[r['pair'][0]]-8<=bb[o.dest]<=ee[r['pair'][0]]+8])
