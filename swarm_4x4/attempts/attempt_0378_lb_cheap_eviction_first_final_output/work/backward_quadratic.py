"""Last exact quadratic reads, with signed exit tags and binary recovery rank."""
from collections import defaultdict
from functools import reduce
from itertools import combinations_with_replacement
from operator import xor
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parents[2]))
from matmul import matmul as mm

MONOMIAL_INDEX = {term: i for i, term in enumerate(combinations_with_replacement(range(32), 2))}


def quad(poly):
    return sum(1 << MONOMIAL_INDEX[m] for m, c in poly if len(m) == 2 and c % 2)


def rank(values):
    pivots = {}
    for value in values:
        while value:
            lead = value.bit_length()
            if lead not in pivots:
                pivots[lead] = value
                break
            value ^= pivots[lead]
    return len(pivots)


def trace(ir):
    inputs, instructions, exits = mm._parse(ir)
    memory = dict(zip(inputs, range(-32, 0)))
    values = {i - 32: (((i,), 1),) for i in range(32)}
    states = [memory.copy()]
    nodes = []
    for t, (op, slots) in enumerate(instructions, 1):
        dst, *src = slots
        if op != "copy" and len(src) == 1:
            src.insert(0, dst)
        reads = [(a, memory[a]) for a in src]
        args = [dict(values[i]) for _, i in reads]
        value = args[0] if op == "copy" else mm._POLYNOMIAL_BINARY[op](*args)
        nodes.append((op, dst, memory.get(dst), reads))
        values[t] = tuple(sorted((m, c) for m, c in value.items() if c))
        memory[dst] = t
        states.append(memory.copy())
    return nodes, states, values, exits


def demanded_reads(nodes, memory, exits):
    """Propagate signed exit tags through the linear part of the quadratic DAG."""
    tags = defaultdict(lambda: [0] * len(exits))
    reads = defaultdict(list)
    for j, a in enumerate(exits):
        tags[memory[a]][j] += 1
        reads[memory[a]].append((len(nodes) + 1, a, memory[a]))
    for t in range(len(nodes), 0, -1):
        op, _, _, sources = nodes[t - 1]
        if not any(tags[t]) or op == "mul":
            continue
        # Cancel duplicate add/sub source edges before treating them as demand.
        signs = (1, -1) if op == "sub" else (1,) * len(sources)
        weights = defaultdict(int)
        for source, sign in zip(sources, signs):
            weights[source] += sign
        for (a, i), w in weights.items():
            if w:
                tags[i] = [x + w*y for x, y in zip(tags[i], tags[t])]
                reads[i].append((t, a, i))
    # Tags accumulated from different uses may cancel at the producer.
    return {i: sorted(r) for i, r in reads.items() if any(tags[i])}


def recover(nodes, states, values, cut, read, addr, cap):
    demand = {addr}
    products = []
    for t in range(read - 1, cut, -1):
        op, dst, _, src = nodes[t - 1]
        if dst in demand:
            demand.remove(dst)
            if op == "mul":
                products.append(t)
            else:
                for a, _ in src:
                    demand.symmetric_difference_update([a])
    values_at_cut = {a: quad(values[i]) for a, i in states[cut].items()}
    seeds = [quad(values[t]) for t in products]
    target = quad(values[states[read - 1][addr]])
    assert target == reduce(xor, (values_at_cut[a] for a in demand), reduce(xor, seeds, 0))
    cheap = [values_at_cut[a] for a in demand if a <= cap]
    all_cheap = [value for a, value in values_at_cut.items() if a <= cap]
    deficit = lambda base: rank(base + [target]) - rank(base)
    return {
        "cut_support": sorted(demand), "fresh_products": sorted(products),
        "deficit_before_fresh": deficit(cheap), "recovery_deficit": deficit(cheap + seeds),
        "all_cheap_recovery_deficit": deficit(all_cheap + seeds),
    }


def downstream_high(nodes, values, live_reads, version, cut, cap):
    """Read ports carrying a nonzero perturbation of the overwritten version."""
    coeff = {version: 1}
    high = []
    for t in range(version + 1, len(nodes) + 1):
        op, _, _, src = nodes[t - 1]
        incoming = [coeff.get(i, 0) for _, i in src]
        if op == "mul":
            # A nonzero linear multiplier cannot consume a quadratic value
            # in a valid degree-two program. Zero kills the perturbation.
            assert all(not c or not values[src[1-k][1]] for k, c in enumerate(incoming))
            continue
        out = incoming[0] - incoming[1] if op == "sub" else sum(incoming)
        if out:
            coeff[t] = out
    for i, c in coeff.items():
        if c:
            high.extend((t, a) for t, a, _ in live_reads.get(i, ()) if t > cut and a > cap)
    return sorted(high)


def screen(path, cap):
    ir = path.read_text()
    nodes, states, values, exits = trace(ir)
    reads = demanded_reads(nodes, states[-1], exits)
    exact = defaultdict(list)
    for v, group in reads.items():
        exact[values[v]].extend(group)
    expensive = [(t, a) for t, (_, _, _, src) in enumerate(nodes, 1) for a, _ in src if a > cap]
    expensive += [(len(nodes) + 1, a) for a in exits if a > cap]
    for t, (_, d, old, _) in enumerate(nodes, 1):
        if d > cap or old not in reads or values[old] == values[t] or not quad(values[old]):
            continue
        later = sorted(r for r in exact[values[old]] if r[0] > t)
        if not later:
            continue
        last, addr, _ = later[-1]
        r = recover(nodes, states, values, t, last, addr, cap)
        window = [(i, a) for i, a in expensive if t < i <= last]
        assert r["recovery_deficit"] <= len(window) + int(addr > cap)
        return dict(file=path.name, cap=cap, cost=mm.score_4x4(ir), overwrite=t,
                    last_original=reads[old][-1], last_restored=later[-1],
                    exact_copies=[a for a, i in states[t].items() if values[i] == values[old]],
                    expensive_total=len(expensive), expensive_window=window,
                    expensive_descendants=downstream_high(nodes, values, reads, old, t, cap), **r)
    return dict(file=path.name, cap=cap, cost=mm.score_4x4(ir), expensive_total=len(expensive))


if __name__ == "__main__":
    work = ROOT / "work"
    controls = {
        "encoded_quadratic": (4, 0, 1),
        "last_quadratic": (4, 0, 0),
        "sparse_last_quadratic": (25, 0, 0),
        "charged_quadratic": (4, 1, 1),
        "fresh_quadratic": (4, 0, 0),
        "unrelated_quadratic": (4, 0, 1),
        "multiplication_overwrite": (4, 0, 0),
        "cheap_chain_quadratic": (25, 0, 0),
    }
    for name, (cap, deficit, n_high) in controls.items():
        result = screen(work / (name + ".ir"), cap)
        print(json.dumps(result))
        assert result["recovery_deficit"] == deficit
        assert len(result["expensive_window"]) >= n_high
        if name != "encoded_quadratic":
            assert len(result["expensive_window"]) == n_high
        assert not result["exact_copies"]
        if name == "cheap_chain_quadratic":
            assert not result["expensive_descendants"] and result["expensive_total"] == 13
    for cap in (4, 9, 16, 25):
        print(json.dumps(screen(ROOT / "candidate" / "best_4x4.ir", cap)))
