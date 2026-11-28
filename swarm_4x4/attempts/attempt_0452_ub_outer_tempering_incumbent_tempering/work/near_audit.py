"""Canonically score seam near misses and apply exact tier cutoff screening."""
import argparse
import collections
from pathlib import Path
import sys

from audit import compatible, decode, records
from score import score_4x4

swarm = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(next((swarm / 'attempts').glob('attempt_0328*')) / 'work'))
from bridge import Parent, Prices, liveness, emit_ir_from_ssa


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--parents', type=Path, default=Path('work/relay.irs'))
    parser.add_argument('--near', type=Path, default=Path('work/near.irs'))
    parser.add_argument('--canonical-only', action='store_true')
    args = parser.parse_args()
    parents = {int(hdr[0]): ir for hdr, ir in records(args.parents) if hdr[0] != 'EXIT'}
    prices = Prices(Parent(parents[0]).prog)
    counts = collections.Counter()
    root = collections.Counter()
    duties = []
    for hdr, ir in records(args.near):
        _, score, src, left, width = map(int, hdr)
        assert score_4x4(ir) == score
        assert compatible(decode(parents[src]), decode(ir), left, width, True, True)
        counts[score] += 1
        if src == 0:
            root[score] += 1
        if score < 665:
            Path('work/near.best.ir').write_text(ir)
        duties.append((score, src, ir))
    print('CANONICAL', dict(counts), 'root', dict(root), flush=True)

    if args.canonical_only:
        return
    counts.clear()
    root.clear()
    for progress, (raw, src, ir) in enumerate(sorted(duties, key=lambda x: (x[0], x[1] != 0)), 1):
        if raw < 665:
            print('PHYSICAL EXIT', src, raw, flush=True)
            return
        program = Parent(ir).prog
        if prices.bound(*liveness(program)) > 664:
            state = 'root_dual'
        else:
            mapping, cost, state = Prices(program).solve_cutoff(664)
            if mapping is not None:
                result = emit_ir_from_ssa(program, mapping)
                assert score_4x4(result) == cost < 665
                Path('work/near.best.ir').write_text(result)
                print('EXACT EXIT', src, raw, cost, flush=True)
                return
        counts[state] += 1
        if src == 0:
            root[state] += 1
        if progress % 100 == 0:
            print('PROGRESS', progress, dict(counts), 'root', dict(root), flush=True)
    print('DONE', dict(counts), 'root', dict(root), flush=True)


if __name__ == '__main__':
    main()
