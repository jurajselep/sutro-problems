"""Build paired-endpoint shuffle requests connected by the partial-sum edge."""
from itertools import chain
import json
import random
from shuffle import Trace, WORK, members, mask

trace = Trace((WORK/'control.ir').read_text())
rng = random.Random(352)
requests = []
seen = set()
for p,q in trace.targets:
    if q-p < 15:
        continue
    core = (1 << p) | (1 << q)
    allowed = mask(i for i in trace.order if min(abs(i-p),abs(i-q)) <= 12)
    for sample in range(70):
        region = core
        for _ in range(rng.randint(1,6)):
            neighbor = 0
            for i in members(region):
                neighbor |= trace.neighbors[i]
            choices = tuple(members(neighbor & allowed & ~region))
            if not choices:
                break
            region |= 1 << rng.choice(choices)
        for endpoint,cut in chain(((p,p+d) for d in (1,2,4)),
                                  ((q,q-d) for d in (0,1,3,5))):
            key = (region,p,q,endpoint,cut)
            if key in seen or not 1 <= trace.boundary_at(region,cut).bit_count() <= 5:
                continue
            seen.add(key)
            requests.append(dict(region=list(members(region)),target=[p,q],endpoint=endpoint,cut=cut))
rng.shuffle(requests)
(WORK/'paired-regions.json').write_text(json.dumps(requests,separators=(',',':'))+'\n')
print('requests',len(requests))
