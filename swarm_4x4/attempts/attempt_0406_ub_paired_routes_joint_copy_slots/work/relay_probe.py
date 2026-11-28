"""Enumerate separated relay routes while retaining fixed arithmetic."""
from collections import Counter
from itertools import product
from pathlib import Path
import random
import sys

sys.dont_write_bytecode = True
WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parents[1].glob('attempt_0213*/work'))))
from probe import ea, input_routes, rebuild


def routes(base, paired_reader=False):
    _, copies, uses = input_routes(base)
    for root, group in enumerate(uses):
        reads = [i for i, _ in group]
        if len(reads) != 4:
            continue
        for part in ((1,1,2,2), (1,2,1,2), (0,1,2,2), (1,0,2,2)):
            first = min(p for p, k in zip(reads, part) if k == 1)
            late = min(p for p, k in zip(reads, part) if k == 2)
            if first >= late:
                continue
            for a, b in product(range(max(0,first-2),first+1), range(max(first+1,late-3),late+1)):
                edits = {root: ((a,b), part)}
                yield root, edits, None
                if paired_reader:
                    # Move the other operand's capture together with the late product.
                    peer = next((s for s, us in enumerate(uses) if s != root and any(i==late for i,_ in us)), None)
                    if peer is not None and len(copies[peer])==1 and len(uses[peer])==4:
                        ps = [i for i,_ in uses[peer]]
                        for division in (1,2,3):
                            for gap in {ps[division], max(0,ps[division]-2)}:
                                yield root, edits | {peer:((gap,), (0,)*division+(1,)*(4-division))}, None


def main():
    rng = random.Random(406)
    best, rank = 680, ()
    scores = Counter()
    limit = int(sys.argv[1])
    for path in map(Path, sys.argv[2:]):
        base,_ = ea.parse_ir_to_ssa(path.read_text())
        cases = list(routes(base))
        rng.shuffle(cases)
        # Probe recent operands whose original route already pays for a capture.
        _, copies, uses = input_routes(base)
        cases.sort(key=lambda case: (not copies[case[0]], -uses[case[0]][0][0]))
        seen = set()
        for root, edits, move in cases[:limit]:
            trace = rebuild(base, edits, move)
            if trace is None or tuple(trace.ops) in seen:
                continue
            seen.add(tuple(trace.ops))
            addresses, score, exact = ea.solve_tier_exact(trace, max_tier=8, cutoff=best+1, time_limit=.65)
            scores[score,exact,bool(addresses)] += 1
            if addresses and exact:
                _, cs, us = input_routes(trace)
                a,b = cs[root]
                h = [addresses[root],addresses[trace.ops[a].dest],addresses[trace.ops[b].dest]]
                tier = list(map(ea.addr_cost,h))
                quality = (len(set(edits[root][1])), len(set(tier)), b-a)
                if score < best or (score == best and quality > rank):
                    best,rank = score,quality
                    ir = ea.emit_ir_from_ssa(trace, addresses)
                    assert ea.verify_and_score_ir(ir)==score
                    (WORK/'probe.ir').write_text(ir)
                    (WORK/'probe.recipe').write_text(repr((str(path),root,edits,move,score))+'\n')
                    print('witness',score,path,root,edits,move,h,tier,(a,b),[i for i,_ in us[root]],flush=True)
        print('summary',path,len(seen),sorted(scores.items()),flush=True)

if __name__ == '__main__':
    main()
