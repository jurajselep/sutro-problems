"""Drain a residual input line via one cut and its smallest mixed-index packet."""
from argparse import ArgumentParser
from itertools import combinations
import random

from panel468 import lines, product, pull, releases, scan

def packets():
    ps = tuple(product)
    for label, readers in lines.items():
        last = readers[-1]
        if last not in product:
            continue
        tail_panel = ps.index(last) // 4
        for cut in reversed(range(max(0, last-26), last)):
            remaining = tuple(i for i in readers if i >= cut)
            if len(remaining) > 4:
                continue
            left = next((j//4 for j,i in enumerate(ps) if i >= cut), 16)
            if not left < tail_panel:
                continue
            # An extra product from the same row (A) or column (B) can pull
            # part of the adjoining inner panel through the same cut.
            if label[0] == 'A':
                match = lambda i: product[i][0] == label[1] and product[i][2] != label[2]
            else:
                match = lambda i: product[i][1] == label[2] and product[i][2] != label[1]
            extras = [i for i in ps if cut <= i <= last+7 and match(i)]
            for extra_count in range(min(2, len(extras))+1):
                for subset in combinations(extras, extra_count):
                    for folds in range(3):
                        packet = tuple(sorted((*remaining, *subset)))
                        order = pull(cut, packet, folds)
                        if any(tag == label for tag, _, _ in releases(order)):
                            yield (label, cut, packet, folds), order

if __name__ == '__main__':
    ap = ArgumentParser()
    ap.add_argument('part', type=int, choices=(0,1))
    args = ap.parse_args()
    unique = {}
    for label, order in packets():
        unique.setdefault(order, label)
    trials = list((label, order) for order, label in unique.items())
    random.Random(468).shuffle(trials)
    print('POOL', len(trials), flush=True)
    scan(f'ribbons{args.part}', trials[args.part::2])
