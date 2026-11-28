"""Replay fixed count-path address chronologies under disjoint interval bounds."""
import json
from itertools import combinations, product
from pathlib import Path

root = Path(__file__).resolve().parents[1]
source = root.parent / 'attempt_0323_lb_cheap_eviction_first_final_output/work/traces448.json'
paths = json.loads(source.read_text())['paths']
dimensions = [0, 8, 12, 16, 16, 20, 20, 24, 24, 24, 28, 28, 28, 32, 32, 32, 32]

def analyze(record, threshold, exact_labels=False):
    events, exits = record['events'], record['exits']
    memory = {a: False for a in record['inputs']}
    writes = {}
    source_events = []
    for pc, (_, dst, sources, result, final) in enumerate(events):
        source_events.append([(a, writes.get(a, -1), memory[a]) for a in sources])
        writes[dst] = pc
        memory[dst] = result
    cuts = sorted(writes[a] + 1 for a in exits)
    assert len(cuts) == len(set(cuts)) == 16

    def interval(lo, hi, active):
        targets = [j for j, a in enumerate(exits)
                   if writes[a] < hi and (lo == 0 or a <= threshold or writes[a] >= lo)]
        imports = set()
        linear = quadratic = 0
        active_low = {exits[j] for j in targets if writes[exits[j]] < lo and exits[j] <= threshold}
        for step in source_events[lo:hi]:
            for a, birth, q in step:
                if birth >= lo:
                    continue
                if a <= threshold:
                    active_low.add(a)
                    continue
                if lo == 0 and birth != -1:
                    continue
                if not q and birth == -1 and a in imports:
                    continue
                imports.add(a)
                linear += not q
                quadratic += q
        low = len(active_low) if active else threshold
        q_cap = low + quadratic if lo else 0
        if exact_labels:
            need = min((4 * (r.bit_count() + c.bit_count()) + debt
                        for r, c in product(range(16), repeat=2)
                        if (debt := sum(not ((r >> (x // 4)) & (c >> (x % 4)) & 1)
                                        for x in targets)) <= q_cap), default=100)
        else:
            need = min(dimensions[max(0, len(targets) - e)] + e
                       for e in range(min(q_cap, len(targets)) + 1))
        return need - (low + linear + quadratic), low, linear, quadratic, len(targets)

    results = {}
    for active in (False, True):
        starts = [0, *cuts]
        intervals = {(a,b): interval(a,b,active) for a,b in combinations(starts,2)}
        intervals.update({(a,len(events)): interval(a,len(events),active) for a in cuts})
        results[active] = [(sum(max(0, v[0]) for v in vals), i, j, vals)
                           for (i,a),(j,b) in combinations(enumerate(cuts,1),2)
                           for vals in [[intervals[0,a], intervals[a,b], intervals[b,len(events)]]]]
    return results


if __name__ == "__main__":
    for tier in (4, 9, 16, 25):
        for exact in (False, True):
            newly_excluded = []
            best_new = []
            old_excluded = new_excluded = 0
            for i, path in enumerate(paths):
                r = analyze(path, tier, exact)
                old, new = max(r[False]), max(r[True])
                old_excluded += old[0] > 0
                new_excluded += new[0] > 0
                if old[0] <= 0 < new[0]:
                    newly_excluded.append(i+1)
                best_new.append((new[0],new[1],new[2],i+1,new[3]))
            print('tier',tier,'fixed labels',exact,'baseline',old_excluded,'active',new_excluded,
                  'newly excluded',newly_excluded,'strongest',max(best_new))
