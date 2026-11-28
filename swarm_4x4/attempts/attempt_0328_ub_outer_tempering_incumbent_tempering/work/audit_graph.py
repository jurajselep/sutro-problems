"""Re-score archived witnesses, replay moves, and summarize concrete reachability."""
from collections import Counter, defaultdict, deque
import gzip
import json
from pathlib import Path
import sys

from bridge import Parent, key, signature, verify_and_score_ir, canonicalize_ssa, parse_ir_to_ssa


def replay(parent, move):
    action, *data = move
    if action == 'swap':
        return parent.edit(swap=data)
    if action == 'slide':
        i,j = data
        return parent.edit(relay=(i,j,parent.ops[i].srcs[0]))
    if action == 'relocate':
        return parent.edit(relocate=data)
    if action == 'read':
        return parent.edit(route=data)
    if action == 'handoff':
        relay, route, swap = data
        return parent.edit(swap=swap, relay=relay, route=route)
    if action == 'replace':
        i, dst, source, group, alt, swap = data
        old = parent.ops[i]
        routes = [(q,old.dest,alt) for q in parent.uses[old.dest]]
        routes.extend((q,source,old.dest) for q in group)
        return parent.edit(swap=swap, relay=(i,dst,source), routes=routes)
    if action == 'coupled':
        _, first, second, route = data
        return parent.edit(swap=first, second=second, route=route)
    if action == 'split':
        i,j = data
        return parent.edit(swap=(i,i+1), second=(j,j+1))
    if action == 'packets':
        packet, route = data
        return parent.edit(packet=packet, route=route)
    if action == 'trees':
        return parent.edit(rotations=data[0])
    if action == 'fanout':
        i,gap,other,donated,swap = data
        routes = [(q,parent.ops[i].dest,other) for q in donated]
        return parent.edit(relay=(i,gap,other), routes=routes, swap=swap)
    raise ValueError(action)


def graph(prefix):
    witnesses, orders, reps, seeds, moves = {}, {}, {}, set(), Counter()
    with gzip.open(prefix.with_suffix('.jsonl.gz'), 'rt') as f:
        for line in f:
            rec = json.loads(line)
            ir, idx, cost = rec['ir'], rec['w'], rec['score']
            assert verify_and_score_ir(ir) == cost
            parent = Parent(ir)
            witnesses[idx] = (parent, cost)
    projected, concrete, exits = defaultdict(set), defaultdict(set), []
    for line in prefix.with_suffix('.edges.jsonl').read_text().splitlines():
        source, target, w, cost, move, is_rep = json.loads(line)
        child, expected = witnesses[w]
        assert cost == expected
        if is_rep:
            if target in reps:
                assert reps[target].ir == child.ir
            reps[target] = child
        if target not in orders:
            orders[target] = child.order
        assert orders[target] == child.order
        if source is None:
            seeds.add(target)
            continue
        parent = reps[source]
        program, _ = replay(parent, move)
        assert signature(program) == signature(child.prog) or (
            signature(canonicalize_ssa(program)) == signature(child.prog))
        if expected < 665:
            exits.append((source,target,w,cost))
            continue
        if source != target:
            projected[source].add(target)
            moves[move[0]] += 1
            if is_rep:
                concrete[source].add(target)
    assert len(orders)==len(set(orders.values()))

    def reachable(start, edges):
        queue = deque([start])
        seen = {start}
        while queue:
            for child in edges[queue.popleft()] - seen:
                queue.append(child)
                seen.add(child)
        return seen

    def components(edges):
        undirected = defaultdict(set)
        for p, children in edges.items():
            undirected[p].update(children)
            for child in children:
                undirected[child].add(p)
        left = set(orders)
        sizes = []
        while left:
            reached = reachable(next(iter(left)),undirected)
            sizes.append(len(reached))
            left -= reached
        return sorted(sizes,reverse=True)

    print(prefix, 'witnesses', len(witnesses), 'orders', len(orders),
          'projected edges',sum(map(len,projected.values())),
          'concrete edges',sum(map(len,concrete.values())), 'move types',dict(moves),
          'projected weak components',components(projected),
          'concrete weak components',components(concrete),
          'incumbent reachable',len(reachable(0,concrete)),
          'exit witnesses',exits,flush=True)
    arcs = {(orders[p],orders[q]) for p, children in projected.items() for q in children}
    return set(orders.values()), arcs, {parent.ir for parent, _ in witnesses.values()}


if __name__ == '__main__':
    orders, arcs, witnesses = set(), set(), set()
    for name in sys.argv[1:]:
        new_orders, new_arcs, new_witnesses = graph(Path(name))
        orders.update(new_orders)
        arcs.update(new_arcs)
        witnesses.update(new_witnesses)
    print('MERGED',len(orders),'arithmetic orders',len(arcs),'directed projected edges',
          len(witnesses),'unique scored IRs')
