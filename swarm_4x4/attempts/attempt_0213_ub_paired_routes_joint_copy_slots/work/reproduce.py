"""Replay the selected full trace and its integer-priced fixed-trace bound."""
from pathlib import Path

from paired_price import SCALE, Screen
from probe import ea, input_routes, rebuild

HERE = Path(__file__).resolve().parent
base,_ = ea.parse_ir_to_ssa((HERE/'control.ir').read_text())
edits = {30: ((98,98),(1,2,2,2)), 31: ((82,),(1,1,1,1))}
trace = rebuild(base,edits)
addresses,cost,optimal = ea.solve_tier_exact(trace,max_tier=8,time_limit=3)
assert optimal and cost==665
ir = ea.emit_ir_from_ssa(trace,addresses)
assert ea.verify_and_score_ir(ir)==cost
(HERE/'reproduced.ir').write_text(ir)

# Audit the candidate independently of tie-breaking between equally cheap
# physical colorings, since HiGHS can choose different concrete addresses.
candidate = HERE.parent/'candidate'/'best_4x4.ir'
candidate_trace,candidate_addr = ea.parse_ir_to_ssa(candidate.read_text())
assert trace == candidate_trace
assert ea.verify_and_score_ir(candidate.read_text())==cost
_,cc,uses = input_routes(candidate_trace)
for root in edits:
    nodes=[root]+[candidate_trace.ops[i].dest for i in cc[root]]
    route=[candidate_addr[v] for v in nodes]
    part=[nodes.index(candidate_trace.ops[i].srcs[j]) for i,j in uses[root]]
    assert tuple(part)==edits[root][1]
    for i, pos in enumerate(cc[root]):
        assert candidate_trace.ops[pos].srcs==(nodes[i],)
    print('route',root,route,'tiers',list(map(ea.addr_cost,route)),
          'partition',part,'copy instructions',cc[root])
prices=Screen(candidate_trace,8)
# Tier eight has zero price at every cut. Each omitted higher tier
# has at least the read cost of this existing zero-price tier.
assert all(prices.prefixes[0][:, -1]==0)
floor=(prices.offsets[0]+SCALE-1)//SCALE
assert floor==cost
print('primal',cost,'unrestricted fixed-trace rational ceil lower bound',floor,
      'numerator',prices.offsets[0],'denominator',SCALE)


# The separated descending experiment keeps all three nodes in use.
descending = rebuild(base,{30: ((102,106),(0,1,2,2))})
secondary, score, optimal = ea.solve_tier_exact(descending,max_tier=8,time_limit=3)
assert optimal and score==670
_, copies, _ = input_routes(descending)
route = [secondary[30]] + [secondary[descending.ops[i].dest] for i in copies[30]]
print('descending experiment',route,'partition',[0,1,2,2],'primal',score)
