"""Replay first-head evictions with a joint linear/quadratic SSA certificate."""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(next(Path("..").glob("attempt_0365_*/work")).resolve()))
from two_dual_flow import annihilators, basis, build, contract, disjoint


def span_contains(rows, value):
    while value:
        pivot = value.bit_length()
        if pivot not in rows:
            return False
        value ^= rows[pivot]
    return True


def probe(path):
    score, memory, args, kinds, _, quad, outs, linear = build(path, with_linear=True)
    last = dict.fromkeys(outs, len(memory))
    pure = [{} for _ in memory]
    for j in reversed(args):
        pure[j - 1] = pure[j].copy()
        for v, _ in args[j]:
            last.setdefault(v, j)
            if not quad[v]:
                pure[j - 1] = basis([*pure[j - 1].values(), linear[v]])
    def live(c):
        return {v for v in memory[c].values() if last.get(v, 0) > c}
    def value(v):
        return linear[v] | (quad[v] << 32)
    head = max(c for c, rows in enumerate(pure) if len(rows) == 32) + 1
    z = next(annihilators(pure[head]))
    prev, after = live(head - 1), live(head)
    stable = prev & after
    gone = prev - after
    added = after - prev
    assert added <= {head}
    assert gone <= {v for v, _ in args[head]}
    lin = basis(linear[v] for v in stable)
    removed_rank = len(basis(linear[v] for v in prev)) - len(lin)
    stable_full = basis(value(v) for v in stable)
    carried = [v for v in args if v < head and kinds[v] == "mul" and contract(z, quad[v])
               and span_contains(stable_full, value(v))]
    if len(gone) == removed_rank:
        # Injective linear observation on the dropped dimensions: every
        # purely quadratic prefix combination has a representation in stable.
        before_full = basis(value(v) for v in prev)
        assert len(before_full) - len(stable_full) == removed_rank
    output_ports = [contract(z, quad[v]) for v in outs]
    rank = len(basis(output_ports))
    after_full = basis(value(v) for v in after)
    if len(prev) == 35 and rank == 4:
        head_pool = prev | {head}
        projected = basis(linear[v] | (contract(z, quad[v]) << 32) for v in head_pool)
        assert len(projected) == 36
        assert len(basis([*projected.values(), *[q << 32 for q in output_ports]])) == 36
        # A reduction with linear columns as pivots extracts the exact
        # quadratic kernel. Its dimension is three on these width-35 cuts.
        packed = basis((linear[v] << 1024) | quad[v] for v in prev)
        kernel = [q for q in packed.values() if q.bit_length() <= 1024]
        assert len(kernel) == 3
        assert all(span_contains(after_full, q << 32) for q in kernel)
    else:
        kernel = []
    # Count the physical quadratic paths to exits after removing the head seed.
    source = {v for v in stable if contract(z, quad[v])}
    edges = [(v, j) for j, srcs in args.items() if j > head and kinds[j] != "mul"
             for v, _ in srcs if contract(z, quad[v]) and contract(z, quad[j])]
    sinks = {("out", k) for k, v in enumerate(outs) if contract(z, quad[v])}
    edges += [(v, ("out", k)) for k, v in enumerate(outs) if ("out", k) in sinks]
    paths = disjoint(edges, source, sinks)
    assert paths + bool(head in added and contract(z, quad[head])) >= rank
    peak = max(len(live(c)) for c in range(len(memory)))
    cheap = sum(a <= 25 and v in prev for a, v in memory[head - 1].items())
    cut_charge = len(prev) - cheap
    return (path.name, score, head, (len(prev), len(after)), (len(gone), removed_rank),
            len(pure[head]), paths, carried, len(kernel), cut_charge, peak)


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        print(*probe(Path(arg)), sep="\t", flush=True)
