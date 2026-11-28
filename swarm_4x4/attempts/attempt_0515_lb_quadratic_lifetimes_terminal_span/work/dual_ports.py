"""Test the dual of the epoch-image criterion on residual rank panels."""
import argparse
from functools import cache
from pathlib import Path
import sys

ATTEMPTS = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0451_*/work"))))
from image_ports import basis, contained, image_choices, tagged_forms
from epoch_ports import build, optimize, prepare
from residual_probe import form_rows


def contract(rows, direction):
    result = 0
    while direction:
        bit = direction & -direction
        result ^= rows[bit.bit_length() - 1]
        direction ^= bit
    return result


def dual_choices(trace, cut, stop, prepared, rank_filter, panels_mode="coordinate",
                 removed_log=False, allow_same=False, epoch_mode="stacked"):
    _, states, args, kinds, _, quad, _ = trace
    tags = tagged_forms(trace, cut, stop)
    panels = set()
    coordinate_union = 0
    for rank, group in prepared[0].items():
        if not rank or (rank_filter is not None and rank not in rank_filter):
            continue
        support = 0
        residual_rows = [form_rows(residual) for _, residual in group]
        for rows in residual_rows:
            for row in rows:
                support |= row
        coordinate_union |= support
        if panels_mode in ("coordinate", "all"):
            panels.add(tuple(1 << i for i in range(32) if support >> i & 1))
        if panels_mode in ("rank-span", "all"):
            panels.add(basis(row for rows in residual_rows for row in rows))
        if panels_mode in ("per-output", "all"):
            panels.update(basis(rows) for rows in residual_rows)
    if panels_mode == "union":
        panels.add(tuple(1 << i for i in range(32) if coordinate_union >> i & 1))

    @cache
    def profile(version):
        # The epoch forms are symmetric. The transpose of the stacked
        # contraction map has the individual epoch columns as generators.
        forms = [form_rows(q) for q in tags[version]]
        if epoch_mode == "ordinary":
            cohorts = [(form_rows(quad[version]),)]
        elif epoch_mode == "separate":
            cohorts = [forms, *((form,) for form in forms)]
        else:
            cohorts = [forms]
        return tuple(basis(contract(form, direction) for form in cohort for direction in panel)
                     for panel in sorted(panels) for cohort in cohorts)

    @cache
    def same_image(source, result):
        return all(contained(a, b) and contained(b, a)
                   for a, b in zip(profile(source), profile(result)))

    @cache
    def allowed(left, right, target):
        return all(contained(a, basis(b + c)) and contained(b, basis(a + c))
                   and contained(c, basis(a + b))
                   for a, b, c in zip(profile(left), profile(right), profile(target)))

    for step, _, old in image_choices(trace, cut, stop, prepared, "both", None):
        if not allow_same and any(tags[step]):
            old = {ports for ports in old if len(ports) != 2 or ports[0] != ports[1]}
        zero = [v for v in states[step - 1].values() if not quad[v]]
        new = set()
        for ports in old:
            versions = [v for v, _ in ports]
            if kinds[step] == "copy":
                accept = any(same_image(v, step) for v in (versions or zero))
            else:
                accept = any(allowed(v, w, step)
                             for v in ([versions[0]] if versions else zero)
                             for w in ([versions[1]] if len(versions) == 2 else zero))
            if accept:
                new.add(ports)
        actual = tuple(sorted((v, a) for v, a in args[step] if quad[v]))
        assert actual in new, (step, actual)
        if removed_log:
            for ports in sorted(old - new):
                print("removed", step, kinds[step], ports, "actual", actual, flush=True)
        yield step, old, new


def probe(path, cuts, tiers, rank_filter, panels_mode, removed_log, allow_same, epoch_mode):
    trace = build(path)
    cost, _, args, _, _, quad, ends = trace
    for index in cuts:
        cut, stop = sorted(ends)[index - 1], max(ends)
        prepared = prepare(trace, cut, stop, None)
        groups, _, _, deadlines, merges = prepared
        gates = list(dual_choices(trace, cut, stop, prepared, rank_filter, panels_mode, removed_log, allow_same, epoch_mode))
        removed = sum(len(old - new) for _, old, new in gates)
        for tier in tiers:
            actual = tuple(sum(bool(quad[v]) and ((a > tier) == high)
                               for s in range(cut + 1, stop + 1) for v, a in args[s])
                           for high in (False, True))
            old = optimize(gates, tier, deadlines, merges, tagged=False)
            new = optimize(gates, tier, deadlines, merges, tagged=True)
            cheap, expensive = actual
            assert all(a <= b <= c for a, b, c in
                       zip(old, new, (*actual, cheap + expensive, cheap + 2*expensive)))
            print(path.name, cost, index, tier, {r: len(g) for r, g in sorted(groups.items())},
                  old, new, actual, "removed", removed, flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("paths", type=Path, nargs="+")
    cli.add_argument("--cuts", type=int, nargs="+", default=[1, 3, 7, 11, 15])
    cli.add_argument("--tiers", type=int, nargs="+", default=[4, 16, 25])
    cli.add_argument("--ranks", type=int, nargs="+")
    cli.add_argument("--panels", choices=["coordinate", "union", "rank-span", "per-output", "all"],
                     default="coordinate")
    cli.add_argument("--show-removed", action="store_true")
    cli.add_argument("--allow-same", action="store_true",
                     help="preserve the prior baseline's repeated nonzero operands")
    cli.add_argument("--epochs", choices=["ordinary", "stacked", "separate"],
                     default="stacked")
    cfg = cli.parse_args()
    for path in cfg.paths:
        probe(path, cfg.cuts, cfg.tiers, cfg.ranks, cfg.panels, cfg.show_removed, cfg.allow_same, cfg.epochs)
