"""Check the 664 cap for sampled native orders under exact tier capacities."""
import argparse
from collections import Counter
from pathlib import Path
import random
import sys

from audit import records
from score import score_4x4

swarm = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(next((swarm / 'attempts').glob('attempt_0328*')) / 'work'))
from bridge import Parent, Prices, liveness, signature, emit_ir_from_ssa


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('archive', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('count', type=int)
    args = parser.parse_args()
    data = list(records(args.archive))
    base = Parent(data[0][1]).prog
    prices = Prices(base)
    random.Random(452).shuffle(data)
    limits = Counter()
    seen = set()
    for hdr, ir in data:
        if hdr[0] == 'EXIT':
            continue
        prog = Parent(ir).prog
        route = signature(prog)
        if route in seen:
            continue
        seen.add(route)
        if prices.bound(*liveness(prog)) > 664:
            limits['root_dual'] += 1
        else:
            mapping, cost, state = Prices(prog).solve_cutoff(664)
            limits[state] += 1
            if mapping is not None:
                candidate = emit_ir_from_ssa(prog, mapping)
                assert score_4x4(candidate) == cost
                args.output.write_text(candidate)
                print('EXIT', hdr, cost, dict(limits), flush=True)
                return
        if len(seen) % 200 == 0:
            print(len(seen), dict(limits), flush=True)
        if len(seen) == args.count:
            break
    print('DONE', len(seen), dict(limits), flush=True)


if __name__ == '__main__':
    main()
