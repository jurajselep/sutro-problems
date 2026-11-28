"""Exact GF(2) joint cut demand: suffix pure reads and unfinished outputs."""
import csv
import sys
from pathlib import Path

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
REPO = SWARM.parent
sys.path.insert(0, str(next((SWARM / 'attempts').glob('attempt_0098_*/work/dependency_paths.py')).parent))
from dependency_paths import build, rank_mod

TIERS = (1, 4, 9, 16, 25)

def test(path):
    score, states, args, kinds, dsts, quad, ends, linear = build(path, with_linear=True)
    full = {v: (quad[v] << 32) | linear[v] for v in quad}
    rows = []
    for cut, state in enumerate(states):
        free = [full[v] for v in ends if v <= cut]
        outputs = [full[v] for v in ends if v > cut]
        products = [full[v] for v in kinds if v > cut and kinds[v] == 'mul' and quad[v]]
        pure_reads = {v for j in kinds if j > cut for v, _ in args[j] if not quad[v]}
        operands = {v for j in kinds if j > cut and kinds[j] == 'mul'
                    and quad[j] for v, _ in args[j]}
        pure = list(map(full.__getitem__, pure_reads))
        mul = list(map(full.__getitem__, operands))
        sources = {(a, v) for j in kinds if j > cut for v, a in args[j] if v <= cut}
        assert all(state[a] == v for a, v in sources)
        actual = [full[v] for a, v in sources]
        seeds = free + products
        assert rank_mod(seeds + actual, pure + outputs) == 0
        qdim = rank_mod(seeds, outputs)
        ldim = rank_mod([], pure)
        joint = qdim + ldim
        for tier in TIERS:
            cheap = [full[v] for a, v in state.items() if a <= tier]
            cheap_live = [full[v] for a, v in sources if a <= tier]
            high = [(a, v) for a, v in sources if a > tier]
            high_actual = len(high)
            high_q = sum(bool(quad[v]) for _, v in high)
            joint_dim = rank_mod(seeds + cheap, pure + outputs)
            only_q = rank_mod(seeds + cheap, outputs)
            only_l = rank_mod(seeds + cheap, pure)
            mul_joint = rank_mod(seeds + cheap, mul + outputs)
            live_dim = rank_mod(seeds + cheap_live, pure + outputs)
            # Give every high linear-only crossing for free to bound high Q sources.
            free_pure = [full[v] for a, v in state.items() if a > tier and not quad[v]]
            paid_q = rank_mod(seeds + cheap + free_pure, pure + outputs)
            # Opposite relaxation: give every high Q crossing for free.
            free_quad = [full[v] for a, v in state.items() if a > tier and quad[v]]
            paid_l = rank_mod(seeds + cheap + free_quad, pure + outputs)
            assert joint_dim <= live_dim <= high_actual
            assert paid_q <= high_q and paid_l <= high_actual - high_q
            assert joint_dim >= max(only_q, only_l, mul_joint, joint-tier)
            rows.append(dict(trace=path.name, score=score, cut=cut, tier=tier, finalized=len(free),
                             ldim=ldim, qdim=qdim, joint=joint, naive=max(0,joint-tier),
                             only_l=only_l, only_q=only_q, joint_dim=joint_dim,
                             mul_joint=mul_joint, live_dim=live_dim, paid_q=paid_q,
                             paid_l=paid_l, high_actual=high_actual, high_q=high_q))
    for tier in TIERS:
        cuts = [r for r in rows if r['tier'] == tier]
        fields = ('naive','only_l','only_q','joint_dim','mul_joint','live_dim','paid_q','paid_l')
        print(path.name, score, tier, 'max', ' '.join(f'{f}={max(r[f] for r in cuts)}' for f in fields),
              'strict_sum', sum(r['joint_dim'] > r['only_l'] + r['only_q'] for r in cuts),
              'crit', [(r['cut'], r['ldim'], r['qdim'], r['joint_dim'], r['paid_q'], r['high_actual'])
                      for r in cuts if r['ldim'] < 32 and cuts[max(0,r['cut']-1)]['ldim'] == 32])
    return rows

def main():
    paths = [WORK.parent / 'candidate/best_4x4.ir', REPO / 'matmul/submissions/best_667.ir']
    paths += sorted((SWARM / 'attempts').glob('attempt_0077_*/work/*colored.ir'))
    paths += sorted((SWARM / 'attempts').glob('attempt_0084_*/work/sym_1_strassen.ir'))
    rows = [r for path in (list(map(Path, sys.argv[1:])) or paths) for r in test(path)]
    with (WORK / 'joint_cuts.csv').open('w') as out:
        writer = csv.DictWriter(out, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)

if __name__ == '__main__':
    main()
