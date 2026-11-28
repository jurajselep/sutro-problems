"""Rebuild and inspect the selected A[1,3] to A[2,3] address-one exchange."""
from collections import Counter
from pathlib import Path

from coalesce import HERE, ea, rewrite
from compact import orders


def profile(label, p, address):
    sem = ea.decompile_semantics(p)
    n,b,e,r,_,_ = ea.extract_liveness_and_cliques(p)
    print(label)
    for v in range(n):
        if sem[v] in (('A',1,3),('A',2,3)):
            print('value',sem[v],v,'address',address[v],'live cuts',(b[v],e[v]),'reads',r[v])
    by_op = Counter({k:sum(ea.addr_cost(address[s]) for op in p.ops if op.code==k for s in op.srcs)
                     for k in ('mul','add','copy')})
    by_op['exit'] = sum(ea.addr_cost(address[v]) for v in p.outputs)
    print('read costs', dict(by_op))
    return sem


def main():
    seed = (HERE/'twin.ir').read_text()
    base, original = ea.parse_ir_to_ssa(seed)
    want = ('block',(119,120,121),92)
    order = next(order for desc,order in orders(base,117,118,111,133) if desc==want)
    merged = rewrite(base,117,118,91,7,order)
    assert merged
    rebuilt, cost, exact = ea.solve_tier_exact(merged, cutoff=666,time_limit=2)
    assert rebuilt and cost==665 and exact
    other = ea.emit_ir_from_ssa(merged,rebuilt)
    assert ea.verify_and_score_ir(seed) == ea.verify_and_score_ir(other) == 665
    cand = (HERE/'compact_665_093f885732.ir').read_text()
    selected, physical = ea.parse_ir_to_ssa(cand)
    assert selected==merged and ea.verify_and_score_ir(cand)==665
    before = profile('seed',base,original)
    after = profile('coalesced',selected,physical)
    assert original[117]==physical[117]==1
    assert before[117]==('A',1,3) and after[117]==('A',2,3)
    print('selected legal trace and rebuilt exact allocation both score 665')


if __name__ == '__main__':
    main()
