"""Rank-class image-space refinement of the fixed-version epoch read floor."""
import argparse
from functools import cache
from pathlib import Path
import sys

ATTEMPTS = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0392_*/work"))))
from epoch_ports import build, options, optimize, prepare
from residual_probe import form_rows


def basis(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length()
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return tuple(pivots[pivot] for pivot in sorted(pivots, reverse=True))


def contained(rows, span):
    for row in rows:
        for pivot in span:
            if row >> (pivot.bit_length() - 1) & 1:
                row ^= pivot
        if row:
            return False
    return True


def tagged_forms(trace, cut, stop):
    _, states, args, kinds, _, quad, ends = trace
    epoch = 1
    size = 1 + sum(cut < end <= stop for end in ends)
    tags = {v: (quad[v],) + (0,) * (size - 1) for v in states[cut].values()}
    for step in range(cut + 1, stop + 1):
        vector = [0] * size
        if kinds[step] == "mul":
            vector[epoch] = quad[step]
        else:
            for v, _ in args[step]:
                for i, q in enumerate(tags[v]):
                    vector[i] ^= q
        tags[step] = tuple(vector)
        epoch += step in ends
    return tags


def image_choices(trace, cut, stop, prepared, mode, ranks=None, principal=False):
    """Project to each rank class's variable support; compare epoch images.

    For A+B=C every image is contained in the sum of the other two.
    The joint image stacks the responses to common contraction directions
    across epochs. Principal panels also restrict the contraction directions.
    """
    _, states, args, kinds, _, quad, _ = trace
    tags = tagged_forms(trace, cut, stop)
    groups = prepared[0]
    panels = set()
    for rank, group in groups.items():
        if not rank or (ranks is not None and rank not in ranks):
            continue
        support = 0
        for _, residual in group:
            output_support = 0
            for row in form_rows(residual):
                output_support |= row
            support |= output_support
            if principal:
                panels.add((output_support, output_support))
        panels.add(((1 << 32) - 1, support))

    @cache
    def profiles(v):
        out = []
        rows = [form_rows(q) for q in tags[v]]
        for domain, mask in sorted(panels):
            directions = [i for i in range(32) if domain >> i & 1]
            if mode in ("epoch", "both"):
                out.extend(basis(component[i] & mask for i in directions) for component in rows)
            if mode in ("joint", "both"):
                out.append(basis(sum((component[i] & mask) << (32 * j)
                                     for j, component in enumerate(rows))
                                 for i in directions))
        return tuple(out)

    @cache
    def compatible(left, right, target):
        for a, b, c in zip(profiles(left), profiles(right), profiles(target)):
            if not (contained(a, basis(b + c)) and contained(b, basis(a + c))
                    and contained(c, basis(a + b))):
                return False
        return True

    # Predecessor options expose charged quadratic operands only. Reconstruct
    # zero-form candidates because a zero ordinary wedge can have nonzero tags.
    for step, _, old in options(trace, cut, stop, prepared, "blocks", None):
        pure = [v for v in states[step - 1].values() if not quad[v]]
        new = set()
        for ports in old:
            vs = [v for v, _ in ports]
            if kinds[step] == "copy":
                if any(all(contained(a, b) and contained(b, a)
                           for a, b in zip(profiles(v), profiles(step)))
                       for v in (vs or pure)):
                    new.add(ports)
            else:
                for left in ([vs[0]] if vs else pure):
                    for right in ([vs[1]] if len(vs) == 2 else pure):
                        if compatible(left, right, step):
                            new.add(ports)
                            break
        actual = tuple(sorted((v, a) for v, a in args[step] if quad[v]))
        assert actual in new, (step, actual)
        yield step, old, new


def probe(path, cuts, tiers, mode, ranks, principal):
    trace = build(path)
    cost, _, args, _, _, quad, ends = trace
    for index in cuts:
        cut, stop = sorted(ends)[index - 1], max(ends)
        prepared = prepare(trace, cut, stop, None)
        groups, _, _, deadlines, merges = prepared
        gates = list(image_choices(trace, cut, stop, prepared, mode, ranks, principal))
        rejected = sum(len(old - new) for _, old, new in gates)
        for tier in tiers:
            actual = [sum(bool(quad[v]) and ((addr > tier) == high)
                          for step in range(cut + 1, stop + 1)
                          for v, addr in args[step]) for high in (False, True)]
            c, e = actual
            old = optimize(gates, tier, deadlines, merges, tagged=False)
            new = optimize(gates, tier, deadlines, merges, tagged=True)
            assert all(x <= y <= z for x, y, z in zip(old, new, [c, e, c + e, c + 2*e]))
            print(path.name, cost, index, tier, {r: len(g) for r, g in sorted(groups.items())},
                old, new, actual, "removed", rejected, flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("paths", type=Path, nargs="+")
    cli.add_argument("--cuts", type=int, nargs="+", default=[3, 7, 11, 15])
    cli.add_argument("--tiers", type=int, nargs="+", default=[4, 16, 25])
    cli.add_argument("--mode", choices=["epoch", "joint", "both"], default="both")
    cli.add_argument("--ranks", type=int, nargs="+")
    cli.add_argument("--principal", action="store_true")
    cfg = cli.parse_args()
    for path in cfg.paths:
        probe(path, cfg.cuts, cfg.tiers, cfg.mode, cfg.ranks, cfg.principal)
