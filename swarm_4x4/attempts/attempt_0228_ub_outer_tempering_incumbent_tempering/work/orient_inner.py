"""Repack each adjoint inner panel in row, column or two-by-two orientations."""
from itertools import product
import random
import sys
import time

from adjoint_a import WORK, capture_runs, lower, measure, parse_ir_to_ssa, transpose


def run(seconds):
    start = time.monotonic()
    rng = random.Random(228)
    original, _ = parse_ir_to_ssa((WORK / 'incumbent.ir').read_text())
    terms = transpose(original)
    panels = []
    for inner in range(4):
        panel = [t for t in terms if t[0] % 4 == inner]
        row_order = list(dict.fromkeys(t[0] // 4 for t in panel))
        col_order = list(dict.fromkeys(t[1] % 4 for t in panel))
        layouts = []
        for style, flip in product(range(4), (False, True)):
            def key(t):
                row = row_order.index(t[0]//4)
                col = col_order.index(t[1]%4)
                if flip:
                    row = 3-row
                    col = 3-col
                if style == 0:
                    return (col,row)
                if style == 1:
                    return (row,col)
                if style == 2:
                    return (row//2,col//2,row%2,col%2)
                return (col//2,row//2,col%2,row%2)
            layouts.append(sorted(panel,key=key))
        panels.append(layouts)
    best, tried = 10000, 0
    best_pure = 10000
    seen = set()
    hints = []
    opening = iter((order, style, gap) for order in ((0,1,2,3),(3,2,1,0),(0,1,3,2),(3,2,0,1))
                   for style in ((0,0,0,0),(2,2,2,2),(2,3,2,3),(1,0,1,0),(0,2,0,2),(4,4,4,4),
                                 (0,2,2,0),(2,0,0,2),(4,2,4,2),(0,0,2,2),(2,2,0,0))
                   for gap in (2,4,5,6,8))
    while time.monotonic()-start < seconds:
        state = next(opening,None)
        if state is None:
            if hints:
                _, (order,style,gap) = rng.choice(hints)
                order, style = list(order), list(style)
                move = rng.randrange(4)
                if move == 0:
                    a,b = rng.sample(range(4),2)
                    order[a],order[b] = order[b],order[a]
                elif move == 1:
                    a = rng.randrange(4)
                    style[a] = rng.randrange(8)
                elif move == 2:
                    gap = rng.randrange(1,10)
                else:
                    style = [rng.randrange(8) for _ in range(4)]
                state = tuple(order), tuple(style), gap
            else:
                state = (0,1,2,3), tuple(rng.randrange(8) for _ in range(4)), rng.randrange(2,9)
        if state in seen:
            continue
        seen.add(state)
        order, style, gap = state
        ordered = [term for i,k in enumerate(order) for term in panels[k][style[i]]]
        routes = capture_runs(ordered,gap,2,False)
        for drops in (0,1,2):
            cps = [r for r in routes if drops == 0 or r[1] >= (4 if drops==1 else 16)]
            program = lower(ordered,cps,frozenset())
            score, exact, ir = measure(program,.3,best+10)
            tried += 1
            if ir and exact:
                hints.append((score,state))
                hints.sort()
                hints = hints[:24]
            if ir and score < best:
                best = score
                (WORK/'orient_best.ir').write_text(ir)
                print('best', best, state, drops, tried, exact, flush=True)
            if ir and score < best_pure and len(set(i//2 for i in style)) > 1:
                best_pure = score
                (WORK/'orient_mixed.ir').write_text(ir)
    print('done', best, best_pure, tried, flush=True)


if __name__ == '__main__':
    run(float(sys.argv[1]))
