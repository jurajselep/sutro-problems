"""Check that stage masks partition the valid shortened-span paths."""
from collections import Counter, defaultdict

from frontier import Trace, WORK, build_graph, mask, residual_cases, split_stages


def paths(graph, target):
    if graph is None:
        return 0
    _,_,layers,edges,live,limit = graph
    start = next(iter(layers[0]))
    costs = {start:Counter({int(bool(live[0][0]&target)):1})}
    for depth,arcs in enumerate(edges,1):
        after = defaultdict(Counter)
        for state,counts in costs.items():
            for successor in arcs[state]:
                weight = int(bool(live[depth][layers[depth][successor]]&target))
                for used,number in counts.items():
                    if used+weight <= limit:
                        after[successor][used+weight] += number
        costs = after
    return sum(sum(counts.values()) for counts in costs.values())


trace = Trace((WORK/'control.ir').read_text())
for index,(gates,p,q,endpoint,cut) in enumerate(residual_cases()):
    graph = build_graph(trace,mask(gates),p,q,endpoint,cut,18,1)
    target = trace.dest[p]
    count = paths(graph,target)
    cases = split_stages(trace,graph,endpoint,target)
    breakdown = {stages:paths(part,target) for _,stages,part in cases}
    assert sum(breakdown.values())==count > 0
    print(index,'gap',cases[0][0],'paths',count,'partition',breakdown)
