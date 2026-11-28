from pathlib import Path
import sys
sys.dont_write_bytecode = True
W = Path(__file__).resolve().parent
sys.path.insert(0, str(next(W.parent.parent.glob("attempt_0159_*/work"))))
from trace_ports import build, rank_mod

for path in [W / "baseline.ir"]:
    cost, states, args, kinds, dst, quad, outs, lin = build(path, with_linear=True)
    print(path, cost)
    for cut in range(15):
        used = {v for s, reads in args.items() if s > cut for v, a in reads if states[cut].get(a) == v}
        used.update(v for v in outs if states[cut].get(dst[v]) == v)
        pure = rank_mod([], [lin[v] for s, reads in args.items() if s > cut for v, a in reads if not quad[v]])
        width = rank_mod([quad[s] << 32 for s in args if s > cut and kinds[s] == "mul"],
                         [quad[v] << 32 | lin[v] for v in used])
        print(cut, pure, width, len(used))
