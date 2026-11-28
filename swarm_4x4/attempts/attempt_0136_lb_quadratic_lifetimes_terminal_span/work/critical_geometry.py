"""Inspect the head seed in the exact suffix-product quotient at full-rank loss."""
from functools import reduce
from itertools import product
import sys
from pathlib import Path

from joint_quotient import REPO, SWARM, WORK, build, rank_mod
from dependency_paths import bits, insert

def null_basis(vectors):
    rows = {}
    for v in vectors:
        insert(rows, v)
    free = [i for i in range(32) if i + 1 not in rows]
    basis = []
    for i in free:
        v = 1 << i
        for j, row in sorted(rows.items()):
            if (v & row).bit_count() % 2:
                v ^= 1 << (j - 1)
        assert all((r & v).bit_count() % 2 == 0 for r in rows.values())
        basis.append(v)
    return basis

def contract(q, dual):
    out = 0
    for term in bits(q):
        x, y = divmod(term, 32)
        if dual >> x & 1:
            out ^= 1 << y
        if dual >> y & 1:
            out ^= 1 << x
    return out

def mat_rank(x):
    return rank_mod([], [(x >> (4*i)) & 15 for i in range(4)])

def case(path):
    score, states, args, kinds, dsts, quad, ends, lin = build(path, with_linear=True)
    rank = {}
    pieces = {}
    basis = {}
    all_q = [quad[v] for v in ends]
    for j in reversed(kinds):
        rank[j] = len(basis)
        pieces[j] = tuple(basis.values())
        for v, _ in args[j]:
            if not quad[v]:
                insert(basis,lin[v])
    head = next(j for j in kinds if rank[j] < 32)
    before = [quad[j] for j in kinds if j >= head and kinds[j] == 'mul']
    after = [quad[j] for j in kinds if j > head and kinds[j] == 'mul']
    carry = {v for j in kinds if j >= head for v, _ in args[j] if v < head}
    carry |= {v for v in ends if v < head}
    cheap = [(a, v) for a, v in states[head-1].items() if a <= 25 and v in carry]
    high = [(a, v) for a, v in states[head-1].items() if a > 25 and v in carry]
    r_prior = sum(a > 25 for j in kinds if j < head for _, a in args[j])
    r_suffix = sum(a > 25 for j in kinds if j >= head for _, a in args[j])
    r_exit = sum(dsts[v] > 25 for v in ends)
    exact_residual = rank_mod(before, all_q)
    tail_residual = rank_mod(after, all_q)
    dual_basis = null_basis(pieces[head])
    duals = [reduce(int.__xor__, (v for bit, v in zip(mask, dual_basis) if bit), 0)
             for mask in product((0,1), repeat=len(dual_basis)) if any(mask)]
    for dual in duals:
        ra, rb = mat_rank(dual & 65535), mat_rank(dual >> 16)
        targets = [contract(q, dual) for q in all_q]
        dim = rank_mod([], targets)
        seed = contract(quad[head], dual) if kinds[head] == 'mul' else 0
        assert all(contract(q,dual) == 0 for q in after)
        assert dim == 4*ra + 4*rb - ra*rb
        assert rank_mod([seed], targets) <= exact_residual
    print(path.name,score,'head',head,kinds[head], 'dstd',dsts[head],
          'src',tuple(a for _,a in args[head]), 'drop',32-rank[head],
          'exact qdim before/after',exact_residual,tail_residual,
          'cut cheap/high',len(cheap),len(high),'reads pre/suffix/exit',r_prior,r_suffix,r_exit,
          'contract',[(hex(d),rank_mod([], [contract(q,d) for q in all_q]),
                        rank_mod([contract(quad[head],d)] if kinds[head]=='mul' else [],
                                 [contract(q,d) for q in all_q])) for d in duals])

if __name__ == '__main__':
    samples = [WORK.parent / 'candidate/best_4x4.ir', REPO / 'matmul/submissions/best_667.ir']
    samples += sorted((SWARM / 'attempts').glob('attempt_0077_*/work/*colored.ir'))
    samples += sorted((SWARM / 'attempts').glob('attempt_0084_*/work/sym_1_strassen.ir'))
    samples += sorted((SWARM / 'attempts').glob('attempt_0112_*/work/best_r25.ir'))
    for path in list(map(Path, sys.argv[1:])) or samples:
        case(path)
