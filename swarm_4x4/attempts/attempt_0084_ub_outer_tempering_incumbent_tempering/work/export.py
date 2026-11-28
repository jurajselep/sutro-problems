from search import *
q,assign=parse_ir_to_ssa(Path(sys.argv[1]).read_text())
print(len(q.ops))
for v in range(32):
    print(addr_cost(assign[v]))
for op in q.ops:
    print(('copy','add','sub','mul').index(op.code), *op.srcs, *([-1] if len(op.srcs)==1 else []), addr_cost(assign[op.dest]))
print(*q.outputs)
