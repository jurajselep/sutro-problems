"""Check post-overwrite recoverability over GF(2), with exact SSA last uses."""
import json
from itertools import product
import sys
from collections import defaultdict
from pathlib import Path


def analyze(path):
    lines = Path(path).read_text().strip().splitlines()
    parse = lambda s: tuple(map(int, s.split(",")))
    home, outs = parse(lines[0]), parse(lines[-1])
    ops = [(op, parse(args)) for op, args in map(str.split, lines[1:-1])]
    mem = dict(zip(home, range(-32, 0)))
    linear = {i - 32: 1 << i for i in range(32)}
    quadratic = dict.fromkeys(linear, 0)
    parents, old, states = [], [], []
    for step, (op, (dst, *srcs)) in enumerate(ops):
        incoming = [mem[a] for a in srcs]
        parents.append(incoming)
        old.append(mem.get(dst))
        linear[step] = 0
        quadratic[step] = 0
        if op == "mul":
            left, right = (linear[v] for v in incoming)
            for a, b in product(range(32), repeat=2):
                if a != b and left >> a & right >> b & 1:
                    quadratic[step] ^= 1 << (32 * min(a, b) + max(a, b))
        else:
            for v in incoming:
                linear[step] ^= linear[v]
                quadratic[step] ^= quadratic[v]
        mem[dst] = step
        states.append(mem.copy())
    reads = defaultdict(list)
    for a in outs:
        reads[mem[a]].append((len(ops), a))
    for step in reversed(range(len(ops))):
        if reads[step]:
            for a, v in zip(ops[step][1][1:], parents[step]):
                reads[v].append((step, a))

    def span(vectors):
        basis = {}
        for v in vectors:
            while v:
                pivot = v.bit_length()
                if pivot not in basis:
                    basis[pivot] = v
                    break
                v ^= basis[pivot]
        return basis

    def residual(v, basis):
        for pivot, row in sorted(basis.items(), reverse=True):
            if v & (1 << (pivot - 1)):
                v ^= row
        return v

    suffix_basis = {}
    critical = None
    for t in range(len(ops) - 1, -1, -1):
        previous_rank = len(suffix_basis)
        suffix_basis = span([*suffix_basis.values(),
                             *(linear[v] for v in parents[t] if not quadratic[v])])
        if len(suffix_basis) == 32:
            critical = t
            break
    assert critical is not None
    t = critical
    head, (destination, *sources) = ops[t]
    def live_addresses(start):
        live = set(outs)
        for _, (dst, *src) in reversed(ops[start:]):
            live.discard(dst)
            live.update(src)
        return live

    live = live_addresses(t)
    tail_live = live_addresses(t + 1)
    output_use = any(s > t for s,_ in reads[t])
    suffix_occurrences = [a for _, (_, *src) in ops[t:] for a in src] + list(outs)
    prefix_occurrences = [a for _, (_, *src) in ops[:t] for a in src]
    floor = {}
    for cap in range(36):
        bad_head = (head != "mul" or destination not in tail_live
                    or destination > cap or destination not in sources)
        prefix_high = sum(a > cap for a in prefix_occurrences)
        high = [a for a in suffix_occurrences if a > cap]
        floor[cap] = prefix_high + 35 - cap + bad_head
        assert prefix_high + len(high) >= floor[cap]
        if prefix_high + len(high) == 35 - cap:
            assert set(range(1, cap+1)) <= live
            assert len(set(high)) == len(high)
    summary = dict(step=t+1, op=head, dst=destination, srcs=sources,
                   tail_pure_rank=previous_rank, live=len(live),
                   last_read_old=None if not reads[old[t]] else max(reads[old[t]])[0]+1,
                   cheap_live25=sum(a <= 25 for a in live),
                   new_version_in_final_slice=output_use,
                   prefix16=sum(a > 16 for a in prefix_occurrences),
                   prefix25=sum(a > 25 for a in prefix_occurrences),
                   total16=sum(a > 16 for a in prefix_occurrences+suffix_occurrences),
                   total25=sum(a > 25 for a in prefix_occurrences+suffix_occurrences),
                   floor16=floor[16], floor25=floor[25])
    yield {"rank_loss": summary}

    for cap in [1, 4, 9, 16, 25]:
        for t, ((op, (dst, *_)), gone, state) in enumerate(zip(ops, old, states)):
            if dst > cap or gone is None or not linear[gone] or not reads[gone]:
                continue
            # A structural descendant may carry a vanished linear form. Test
            # future multiplication operands with overlapping linear support.
            targets = [(s, a, v) for s in range(t+1, len(ops))
                       if reads[s] and ops[s][0] == "mul"
                       for a, v in zip(ops[s][1][1:], parents[s])
                       if linear[v] & linear[gone]]
            if not targets:
                continue
            live = {a:v for a,v in state.items() if any(s > t for s,_ in reads[v])}
            free = span(linear[v] for a,v in live.items() if a <= cap or v < 0)
            first = targets[0]
            miss = next(((s,a,v) for s,a,v in targets if residual(linear[v],free)), None)
            expensive = sorted((s,a,v) for a,v in live.items() if a > cap and v >= 0
                               for s,_ in reads[v] if t < s)
            yield dict(cap=cap, overwrite=t+1, overwritten=gone, dst=dst,
                       last_read=max(reads[gone])[0]+1,
                       first_product=first[0]+1, first_product_address=first[1],
                       missing_product=None if miss is None else miss[0]+1,
                       missing_product_address=None if miss is None else miss[1],
                       span_rank=len(free),
                       written_high_cut_linear_reads=[(s+1,a,v+1) for s,a,v in expensive if linear[v]][:8])
            break


if __name__ == "__main__":
    for path in sys.argv[1:]:
        print(json.dumps({"trace": path, "cuts": list(analyze(path))}))
