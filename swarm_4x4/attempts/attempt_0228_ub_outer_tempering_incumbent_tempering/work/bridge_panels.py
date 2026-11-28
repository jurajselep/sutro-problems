"""Search two-column bridges in the transposed product panels."""
from collections import defaultdict
from dataclasses import dataclass, replace
from itertools import product
import argparse
import random
import time

from adjoint_a import WORK, transpose, parse_ir_to_ssa, lower, measure


@dataclass(frozen=True)
class Plan:
    order: tuple
    reverse: frozenset = frozenset()
    align: frozenset = frozenset()
    gap: int = 5
    right_style: int = 0
    carry: bool = False
    balance: frozenset = frozenset()
    weave: tuple = ()


def build(panels, plan):
    terms = []
    previous = {}
    for panel in plan.order:
        ordered = panels[panel]
        if panel in plan.reverse:
            ordered = ordered[::-1]
        inner = (panel - 16) // 4
        if panel in plan.align and inner in previous:
            r = {term[0]: i for i, term in enumerate(previous[inner])}
            ordered = sorted(ordered, key=lambda term: r[term[0]])
        previous[inner] = ordered
        terms.extend(ordered)
    if plan.weave:
        offset, order = plan.weave
        start = 4 * offset
        first, second = terms[start:start+4], terms[start+4:start+8]
        by_cotangent = {term[0]: term for term in second}
        second = [by_cotangent[term[0]] for term in first]
        terms[start:start+8] = [a for x, y in order for a in (*first[x], *second[y])]
    uses = defaultdict(list)
    for pos, (lhs, rhs, _) in enumerate(terms):
        uses[lhs].append(pos)
        uses[rhs].append(pos)
    routes = []
    for owner, slots in uses.items():
        if owner >= 16:
            panel = plan.order.index(owner)
            if plan.right_style == 0 and panel == 0:
                continue
            if plan.right_style == 1 and panel < 4:
                continue
            if plan.right_style == 2 and panel % 4 == 0:
                continue
            routes.append((owner, slots[0], tuple(slots), False))
            continue
        groups = [[slots[0]]]
        for slot in slots[1:]:
            if slot - groups[-1][-1] > plan.gap:
                groups.append([])
            groups[-1].append(slot)
        for group in groups:
            if len(group) >= 2:
                routes.append((owner, group[0], tuple(group), plan.carry))
    return lower(terms, routes, plan.balance)


def seed_plans(order):
    yield Plan(order)
    yield Plan(order[::-1])
    for neighbor in range(3):
        lo, hi = 4*neighbor, 4*neighbor+8
        a, b = order[lo:lo+4], order[lo+4:hi]
        for flip, cut in product((False, True), (1, 2, 3)):
            paired = tuple(sorted((*a, *b), key=lambda x: (x-16)//4, reverse=flip))
            yield Plan(order[:lo] + a[:cut] + tuple(x for x in paired if x not in a[:cut]) + order[hi:])
            yield Plan(order[:lo] + a[:cut] + b[:cut] + a[cut:] + b[cut:] + order[hi:])
        for offset in (1, 2, 3):
            yield Plan(order[:lo] + a[:-offset] + b[:offset] + a[-offset:] + b[offset:] + order[hi:])


def geometry_plans(order):
    for width in (8, 12, 16):
        for start in range(0,17-width,4):
            window = order[start:start+width]
            for reflect in (False, True):
                remainder = sorted(window, key=lambda panel: (panel-16)//4, reverse=reflect)
                arranged = order[:start] + tuple(remainder) + order[start+width:]
                for style, gap in product((0,1,2,3), (2,4,6)):
                    yield Plan(arranged, gap=gap, right_style=style)
                for i in range(start,start+width-1):
                    a, b = arranged[i:i+2]
                    if (a-16)//4 != (b-16)//4:
                        continue
                    for stride in (1, 2):
                        groups = tuple((slice(k,k+stride),slice(k,k+stride)) for k in range(0,4,stride))
                        yield Plan(arranged, gap=6, weave=(i,groups))



def mutate(plan, rng):
    move = rng.randrange(8)
    plan = replace(plan, weave=())
    if move == 0:
        new = list(plan.order)
        i = rng.randrange(15)
        j = rng.randrange(i+1,min(16,i+5))
        new[i], new[j] = new[j], new[i]
        return replace(plan, order=tuple(new))
    if move == 1:
        i = rng.randrange(15)
        return replace(plan, order=plan.order[:i]+plan.order[i:i+2][::-1]+plan.order[i+2:])
    if move == 2:
        return replace(plan, reverse=plan.reverse ^ {rng.choice(plan.order)})
    if move == 3:
        return replace(plan, align=plan.align ^ {rng.choice(plan.order)})
    if move == 4:
        return replace(plan, gap=rng.randrange(1,9))
    if move == 5:
        return replace(plan, right_style=rng.randrange(4))
    if move == 6:
        return replace(plan, carry=not plan.carry)
    return replace(plan, balance=plan.balance ^ {rng.randrange(16)})


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument('--seconds', type=float, default=105)
    cli.add_argument('--geometry', action='store_true')
    cli.add_argument('--seed', type=int, default=228)
    args = cli.parse_args()
    rng = random.Random(args.seed)
    deadline = time.monotonic() + args.seconds
    incumbent, _ = parse_ir_to_ssa((WORK / 'incumbent.ir').read_text())
    incumbent_code = tuple(op.code for op in incumbent.ops if op.code != 'copy')
    terms = transpose(incumbent)
    panels = defaultdict(list)
    for term in terms:
        panels[term[1]].append(term)
    orig = tuple(panels)
    best, frontier, count, seen = 10000, [], 0, set()
    initial = iter(geometry_plans(orig) if args.geometry else seed_plans(orig))
    label = "geometry" if args.geometry else "bridge"
    while time.monotonic() < deadline:
        plan = next(initial, None)
        if plan is None:
            _, plan = rng.choice(frontier)
            for _ in range(rng.choice((1, 1, 1, 2, 3))):
                plan = mutate(plan, rng)
        signature = replace(plan, weave=(plan.weave[0], str(plan.weave[1]))) if plan.weave else plan
        if signature in seen:
            continue
        seen.add(signature)
        program = build(panels, plan)
        if tuple(op.code for op in program.ops if op.code != 'copy') == incumbent_code:
            continue
        score, exact, ir = measure(program, limit=.3, cutoff=best+12)
        count += 1
        if ir and exact:
            frontier.append((score, plan))
            frontier.sort(key=lambda match: match[0])
            del frontier[32:]
        if ir and score < best:
            best = score
            (WORK / f'{label}_best.ir').write_text(ir)
            print('best', best, exact, count, plan, flush=True)
    print('done', best, count, len(seen), flush=True)


if __name__ == '__main__':
    main()
