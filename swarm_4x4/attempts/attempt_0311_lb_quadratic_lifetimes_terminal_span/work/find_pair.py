"""Find a warm-up coefficient whose later producer reads a newly staged slot."""
import sys
sys.dont_write_bytecode = True
from dual_cut_probe import build, rank_mod, WORK

base = WORK.parent / 'candidate/best_4x4.ir'
header, *ops = base.read_text().splitlines()
homes = list(map(int, header.split(',')))
_, _, args, kinds, dst, quad, outs, linear = build(base, with_linear=True)
for t, reads in args.items():
    if t < 6 or kinds[t] != 'mul' or dst[t] > 25 or quad[t].bit_count() != 1:
        continue
    masks = [linear[v] for v, _ in reads]
    if any(mask.bit_count() != 1 for mask in masks):
        continue
    x, y = [homes[mask.bit_length()-1] for mask in masks]
    if max(x, y) > 25:
        continue
    for chosen, (_, address) in enumerate(reads):
        operand_addrs = [a for _, a in reads]
        operand_addrs[chosen] = 61
        prefix = [f'mul 60,{x},{y}', 'copy 60,3', *ops[:t-1]]
        patched = [header, *prefix, f'copy 61,{address}',
                   f'mul {dst[t]},{operand_addrs[0]},{operand_addrs[1]}', *ops[t:]]
        path = WORK / 'search_pair.ir'
        path.write_text('\n'.join(patched) + '\n')
        cost, states, a, k, _, q, _, l = build(path, with_linear=True)
        cut = max(s for s in range(len(a)+1) if rank_mod([], [
            l[v] for i, reads in a.items() if i > s for v, _ in reads if not q[v]]) == 32)
        if cut < len(prefix)+1:
            print(t, ops[t-1], x, y, chosen, address, 'cut', cut, 'stage', len(prefix)+1, 'cost', cost)
