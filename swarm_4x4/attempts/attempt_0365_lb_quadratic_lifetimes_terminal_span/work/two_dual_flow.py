"""Rank of the joint quadratic transfer at the second productive-operand loss."""
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(next(Path('../').glob('attempt_0098_*/work')).resolve()))
from dependency_paths import bits, build, disjoint, insert

def basis(xs):
    rows = {}
    for x in xs:
        insert(rows, x)
    return rows

def annihilators(rows):
    for i in range(1, 33):
        if i in rows:
            continue
        z = 1 << (i - 1)
        for j, row in sorted(rows.items()):
            if (z & row).bit_count() % 2:
                z ^= 1 << (j - 1)
        yield z

def contract(z, q):
    out = 0
    for monomial in bits(q):
        i, j = divmod(monomial, 32)
        if z >> i & 1:
            out ^= 1 << j
        if z >> j & 1:
            out ^= 1 << i
    return out

def probe(path):
    cost, states, args, kinds, dest, quad, ends, linear = build(path, with_linear=True)
    pure, productive = [{} for _ in states], [{} for _ in states]
    last_use = {v: len(states) for v in ends}
    for j in reversed(args):
        pure[j-1], productive[j-1] = pure[j].copy(), productive[j].copy()
        for v, _ in args[j]:
            last_use.setdefault(v, j)
            if not quad[v]:
                insert(pure[j-1], linear[v])
            if kinds[j] == 'mul' and quad[j]:
                insert(productive[j-1], linear[v])
    head = max(i for i, b in enumerate(pure) if len(b) == 32) + 1
    second = next((i for i in range(head+1, len(states))
                   if len(productive[i]) < len(productive[head])), None)
    if second is None:
        print(path.name, cost, 'no second productive loss after the last full pure-read cut')
        return
    z = next(annihilators(productive[head]))
    t = next(t for t in annihilators(productive[second]) if t != z)
    def proj(q):
        return contract(z,q) | contract(t,q) << 32
    cut = second-1
    live = [(a,v) for a,v in states[cut].items() if last_use.get(v,0) > cut]
    free = [linear[v] | proj(quad[v]) << 32 for a,v in live if a <= 25]
    seed = proj(quad[second]) << 32
    assert all(proj(quad[j]) == 0 for j in args if j > second and kinds[j] == 'mul')
    suffix = [linear[v] for j in args if j >= second and kinds[j] == 'mul' and quad[j]
              for v,_ in args[j]]
    targets = suffix + [proj(quad[v]) << 32 for v in ends]
    quotient = len(basis(free + [seed] + targets)) - len(basis(free + [seed]))
    high = sum(a > 25 for a,_ in live)
    assert quotient <= high
    # Unit-capacity paths for the two contractions, with the fresh head as
    # a separate producer. No multiplication imports its operand's tag.
    starts = {v for _,v in live if proj(quad[v])}
    seeds = {second} if seed else set()
    sinks = {('output', i) for i,v in enumerate(ends) if proj(quad[v])}
    edges = [(v,j) for j, sources in args.items() if j >= second and kinds[j] != 'mul'
             and proj(quad[j]) for v,_ in sources if proj(quad[v])]
    edges += [(v,('output',i)) for i,v in enumerate(ends) if proj(quad[v])]
    output_rank = len(basis(proj(quad[v]) for v in ends))
    seed_rank = len(basis([proj(quad[second])] + [proj(quad[v]) for v in ends]))
    flows = disjoint(edges, starts, sinks), disjoint(edges, starts | seeds, sinks)
    assert flows[0] >= seed_rank - bool(seed)
    assert flows[1] >= output_rank

    def live_ids(i):
        return [v for v in states[i].values() if last_use.get(v,0) > i]
    peak = max(len(live_ids(i)) for i in range(second))
    productive_rank = len(productive[head])
    first_head = proj(quad[head])
    kernel = basis(linear[v] | proj(quad[v]) << 32 for _,v in live)
    prior = basis(linear[v] | proj(quad[v]) << 32 for v in live_ids(head-1))
    prior_members = [j for j in range(1, head)
        if kinds[j] == 'mul' and contract(z, quad[j]) and
        len(basis(list(prior.values()) + [proj(quad[j]) << 32])) == len(prior)]
    end_members = [j for j in prior_members if len(basis(list(kernel.values()) +
        [proj(quad[j]) << 32])) == len(kernel)]
    distinct_members = [j for j in end_members if contract(z, quad[j]) != contract(z, quad[head])]
    carried = [proj(quad[j]) << 32 for j in end_members]
    head_carried = len(basis(list(kernel.values()) + [first_head << 32])) == len(kernel)
    if head_carried:
        carried.append(first_head << 32)
    all_demands = [seed] + targets + carried
    carry_floor = len(basis(all_demands)) - bool(seed)
    carry_high = len(basis(free + all_demands)) - len(basis(free + [seed]))
    assert carry_floor <= len(live) and carry_high <= high
    print(path.name, cost, 'heads' , head,second, 'output pair rank',output_rank,
          'joint floor',len(basis([seed]+targets))-bool(seed),
          'high quotient/actual',quotient,high, 'quad paths',flows,
          'productive rank',productive_rank, 'peak',peak, 'wedge carry',distinct_members,
          'first wedge carried',head_carried, 'carry-augmented width/high', (carry_floor,carry_high))

if __name__ == '__main__':
    for s in sys.argv[1:]:
        probe(Path(s))
