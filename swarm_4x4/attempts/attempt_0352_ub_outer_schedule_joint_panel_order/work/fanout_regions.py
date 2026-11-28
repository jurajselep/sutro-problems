"""Build requests that move staged-copy fanouts along with a reduction branch."""
import json
import random
from shuffle import Trace, WORK, members, mask

trace = Trace((WORK/'control.ir').read_text())
rng = random.Random(352)
requests = set()
for p,q in trace.targets:
    for endpoint, other, sign in [(p,q,1),(q,p,-1)]:
        neighbors = tuple(members(trace.pred[endpoint] & ~(1<<other)))
        paths = [(endpoint,g) for g in neighbors]
        paths += [(endpoint,g,h) for g in neighbors for h in members(trace.pred[g])
                  if abs(h-endpoint) <= 28 and h != other]
        for path in paths:
            for seed in members(trace.pred[path[-1]] | (1 << path[-1])):
                if trace.ops[seed].code != 'copy':
                    continue
                core = mask(path+(seed,)) | trace.succ[seed]
                if core >> other & 1:
                    continue
                candidates = {core, core | (1<<other)}
                for _ in range(25):
                    r = rng.choice([core,core|(1<<other)])
                    for _ in range(rng.randrange(1,5)):
                        neighbor = 0
                        for i in members(r):
                            neighbor |= trace.neighbors[i]
                        allowed = tuple(i for i in members(neighbor & ~r)
                                        if abs(i-endpoint) <= 22)
                        if not allowed or r.bit_count() >= 10:
                            break
                        r |= 1 << rng.choice(allowed)
                    candidates.add(r)
                for r,d in ((r,d) for r in candidates for d in (1,2,4,7,10,14)):
                    cut = endpoint+d if sign==1 else endpoint-d+1
                    if 1 <= trace.boundary_at(r,cut).bit_count() <= 6:
                        requests.add((tuple(members(r)),p,q,endpoint,cut))
requests = sorted(requests)
rng.shuffle(requests)
(WORK/'fanout-regions.json').write_text(json.dumps([
    dict(region=g,target=[p,q],endpoint=e,cut=c) for g,p,q,e,c in requests
],separators=(',',':'))+'\n')
print('requests',len(requests))
