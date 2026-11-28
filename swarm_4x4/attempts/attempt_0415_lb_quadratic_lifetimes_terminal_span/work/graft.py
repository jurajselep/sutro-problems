"""Insert a high quadratic observation compensated by a cheap recomputation."""
from pathlib import Path
from site_quotient import LINEAR, cut_bound, product, replay
from random import Random

source = Path("candidate/best_4x4.ir")
score, states, ops, outs = replay(source)
cut = 3
lines = source.read_text().strip().splitlines()
live = set(outs)
lives = [live.copy()]
for op, dst, srcs in reversed(ops):
    live = (live - {dst}) | set(srcs)
    lives.append(live)
lives.reverse()
high_cut = {a:v for a,v in states[cut].items() if a > 25 and v > LINEAR}
proposals = []
for ix, (memory, alive) in enumerate(zip(states[cut:], lives[cut:]), cut):
    available = [(a,v) for a,v in memory.items() if a <= 25 and v and v <= LINEAR]
    temp = next((a for a in range(1,26) if a not in alive), None)
    if temp is None:
        continue
    for high, q in high_cut.items():
        if memory.get(high) != q or high not in alive:
            continue
        for u, uv in available:
            for v, vv in available:
                if u >= v or product(uv,vv) != q:
                    continue
                for x in alive:
                    if x <= 25 and memory[x] > LINEAR:
                        proposals.append((ix,temp,u,v,x,high))
print("proposals",len(proposals))
Random(415).shuffle(proposals)
base = cut_bound(states, ops, outs, cut, 25, True)
fixture = Path('work/high_quadratic_graft.ir')
for ix,temp,u,v,x,high in proposals:
    graft = [f'mul {temp},{u},{v}', f'add {x},{x},{high}', f'sub {x},{x},{temp}']
    fixture.write_text('\n'.join(lines[:ix+1] + graft + lines[ix+1:])+'\n')
    nscore, nstates, nops, nouts = replay(fixture)
    nbase = cut_bound(nstates, nops, nouts, cut, 25, True)
    if nbase[2] > base[2] and nbase[1] == base[1]:
        print(score, base, nscore, nbase, ix, graft)
        break
else:
    fixture.unlink(missing_ok=True)
