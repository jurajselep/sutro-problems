"""Build one valid critical-cut stress control with cross-cut cancellation."""
from math import isqrt
from pathlib import Path
import sys

sys.dont_write_bytecode = True
from tagged_cut import build, rank_mod
from tagged_joint import check

source = Path(sys.argv[1])
cost, states, args, kinds, dst, quad, outs, linear = build(source, with_linear=True)
cut = max(i for i in range(len(args)) if rank_mod([], [
    linear[v] for j,use in args.items() if j>i for v,_ in use if not quad[v]]) == 32)
pvalues = {linear[v]: a for a,v in states[cut].items() if not quad[v] and v < 0}
resid = {v: quad[v] for v in states[cut].values()}
for j in range(cut+1,len(args)+1):
    parents = [v for v,_ in args[j]]
    resid[j] = (0 if kinds[j] == 'mul' else resid[parents[0]] if len(parents) == 1
                else resid[parents[0]] ^ resid[parents[1]])
base = [resid[v] for v in outs]
before = rank_mod([],base)
options = []
for j in range(cut+2,len(args)+1):
    if kinds[j] != 'mul' or not quad[j]:
        continue
    parents = [v for v,_ in args[j]]
    if not all(linear[v] in pvalues for v in parents):
        continue
    # These fixtures use positive input copies; only inject plain input products.
    a,b = (pvalues[linear[v]] for v in parents)
    for k,v in enumerate(outs):
        rows = base.copy()
        rows[k] ^= quad[j]
        if rank_mod([],rows) > before:
            price = sum(1+isqrt(x-1) for x in (a,b,dst[j],dst[v],dst[v]))
            options.append((price,j,k,a,b))
_,j,k,a,b = min(options)
h = max(max(m) for m in states)+1
d = dst[outs[k]]
lines = source.read_text().strip().splitlines()
lines[j+1:j+1] = [f'copy {h+1},{dst[j]}']
lines[cut+1:cut+1] = [f'mul {h},{a},{b}']
lines[-1:-1] = [f'add {d},{d},{h}', f'sub {d},{d},{h+1}']
out = Path(__file__).with_name('critical_cancellation.ir')
out.write_text('\n'.join(lines)+'\n')
print('inserted after',cut,'paired with product',j,'output',k)
check(out)
