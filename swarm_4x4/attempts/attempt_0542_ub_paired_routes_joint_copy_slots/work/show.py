from probe import *
for f in sys.argv[1:]:
 p,l=ea.parse_ir_to_ssa(Path(f).read_text())
 roots,users=graph(p)
 names={i:f'{"A" if i<16 else "B"}[{i%16//4},{i%4}]' for i in range(32)}
 b,e=lives(p.ops,p.outputs)
 print(f)
 for op in p.ops[70:]:
  s=[names.get(v,str(v)) for v in op.srcs]
  if op.code=='copy': names[op.dest]=s[0]
  print(op.dest,op.code,s,l[op.dest],b[op.dest],e[op.dest],users[op.dest])
