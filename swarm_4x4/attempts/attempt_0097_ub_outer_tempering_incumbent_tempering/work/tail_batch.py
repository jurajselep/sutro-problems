"""Search exact order and placement in the final slots of diverse neutral vertices."""
from pathlib import Path
from random import Random
from subprocess import run
from sys import argv

from exact_alloc import addr_cost, decompile_semantics, parse_ir_to_ssa

tail=int(argv[1])
rng=Random(97)
seen=set()
attempts=0
root="candidate/best_4x4.ir"
pending=[root]
for pool in ("work/stages.pool","work/window.pool","work/native.pool"):
    rows=[r.split() for r in Path(pool).read_text().splitlines()]
    rng.shuffle(rows)
    pending.extend(name for name,cost,parent,_ in rows if cost=="665" and parent!="0")
for name in pending:
    prog,addr=parse_ir_to_ssa(Path(name).read_text())
    start=len(prog.ops)-tail+32
    sem=decompile_semantics(prog)
    signature=tuple((sem[op.dest],tuple((sem[v],addr_cost(addr[v])) for v in op.srcs))
                    for op in prog.ops[-tail:])
    signature+=(tuple(addr_cost(addr[v]) for v in prog.outputs if v<start),)
    if signature in seen:
        continue
    seen.add(signature)
    out=Path("work/tail_best.ir")
    run(["work/tail_exit",name,str(tail),"180000",str(out)],check=True)
    attempts+=1
    if out.exists() or attempts==int(argv[2]):
        break
print("finished",attempts,flush=True)
