"""Construct connected alternatives around both staged operands of one product."""
import json
import random
from shuffle import Trace, WORK, members, mask

trace = Trace((WORK/'control.ir').read_text())
rng = random.Random(352)
cases = set()
for p,q in trace.targets:
    for endpoint in (p,q):
        for product in members(trace.pred[endpoint]):
            stages = tuple(i for i in members(trace.pred[product]) if trace.ops[i].code=='copy')
            if len(stages) != 2:
                continue
            core = mask((endpoint,product,*stages))
            siblings = tuple(members((trace.succ[stages[0]] | trace.succ[stages[1]]) & ~core))
            for attempt in range(85):
                r = core
                for gate in rng.sample(siblings,rng.randrange(len(siblings)+1)):
                    r |= 1 << gate
                    users = tuple(members(trace.succ[gate] & ~r))
                    if users and r.bit_count() < 10 and rng.random() < .35:
                        r |= 1 << rng.choice(users)
                if r.bit_count() < 11 and rng.random() < .25:
                    r |= (1 << p) | (1 << q)
                for d in (1,3,6,9):
                    cut = endpoint+d if endpoint == p else endpoint-d+1
                    if 1 <= trace.boundary_at(r,cut).bit_count() <= 6:
                        cases.add((tuple(members(r)),p,q,endpoint,cut))
cases = sorted(cases)
rng.shuffle(cases)
(WORK/'two-stage-regions.json').write_text(json.dumps([
    dict(region=r,target=[p,q],endpoint=e,cut=c) for r,p,q,e,c in cases
],separators=(',',':'))+'\n')
print('requests',len(cases))
