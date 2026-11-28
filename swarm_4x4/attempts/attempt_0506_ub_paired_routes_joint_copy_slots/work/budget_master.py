"""Integral route selection with complete exact reduced-cost filtering."""
import argparse
import ctypes
import json
from pathlib import Path
import time

import numpy as np
from ortools.sat.python import cp_model

from search_scipy import Model, N, T, W, ea, menu, previous_dual, ptr, search

native = ctypes.CDLL(str(W / f"budget{T}.so"))
native.enumerate_budget.argtypes = (
    [ctypes.c_int] * 4 + [ptr(np.int32)] * 2 + [ptr(np.int64)] * 2
    + [ctypes.c_int64] * 3 + [ctypes.c_int, ctypes.c_int, ptr(np.uint8), ptr(np.uint8), ptr(np.uint8)]
)
native.enumerate_budget.restype = ctypes.c_int
SCALE = 1 << 20


def exact_prices(model, dual, width):
    prices = np.rint(np.maximum(0, dual) * SCALE).astype(np.int64)
    assert int(prices.sum()) + 2 * T * model.cuts * SCALE < 1 << 52
    minima, _ = model.price(prices.astype(float) / SCALE, width)
    assert np.all(minima * SCALE == np.rint(minima * SCALE))
    return prices, np.rint(minima * SCALE).astype(np.int64)


def enumerate_routes(model, dual, width, cutoff, limit, trim=True, untrimmed_roots=()):
    prices, minima = exact_prices(model, dual, width)
    bound = int(minima.sum() - prices @ model.cap)
    slack = cutoff * SCALE - bound
    if slack < 0:
        return bound, False, 0
    model.price_required = model.cap.copy()
    positive = prices > 0
    model.price_required[~positive] = 0
    model.price_required[positive] = np.maximum(
        model.cap[positive] - slack // prices[positive], 0,
    )
    truncated = 0
    for root, (first, last) in enumerate(zip(model.birth, model.last)):
        paths = np.empty((limit, last-first+1), np.uint8)
        count = native.enumerate_budget(
            model.cuts, width, first, last, model.reads[root], model.slots,
            prices[:model.cuts*T], prices[model.cuts*T:], SCALE,
            minima[root], slack, limit, int(trim and root not in untrimmed_roots), paths, model.need[root], model.ban[root],
        )
        assert count >= 0, (root, count)
        if count == 0:
            return bound, False, truncated
        truncated += count > limit
        for path in paths[:min(count, limit)]:
            model.add(root, path)
    return bound, True, truncated


def solve(model, cutoff, seconds, label, require_fork=False, diversify=False, focus=(), restrict=(), minimize_copies=False, admissible=None, warm_start=False):
    matrix = model.matrix().tocsr()
    cp = cp_model.CpModel()
    chosen = [cp.new_bool_var(f"route_{i}") for i in range(matrix.shape[1])]
    for r in range(matrix.shape[0]):
        ids = matrix.indices[matrix.indptr[r]:matrix.indptr[r+1]]
        if r < N:
            cp.add_exactly_one(chosen[i] for i in ids)
        else:
            capacity = int(model.cap[r-N])
            required = int(model.price_required[r-N])
            if required or len(ids) > capacity:
                cp.add_linear_constraint(sum(chosen[i] for i in ids), required, capacity)
    score = cp_model.LinearExpr.weighted_sum(chosen, model.costs)
    cp.add(score <= cutoff)
    if admissible is not None:
        for i, (root, path) in enumerate(model.columns):
            if not admissible(root, path):
                cp.add(chosen[i] == 0)
    if require_fork:
        # Seek a new coupled late-A case, with both A[2,3] and A[3,3]
        # simultaneously retaining two physical tiers on their own routes.
        for root in (11, 15):
            cp.add(sum(chosen[i] for i, (r, p) in enumerate(model.columns)
                       if r == root and any(mask.bit_count() == 2 for mask in p)) >= 1)
    if focus:
        for root in focus:
            cp.add(sum(chosen[i] for i, (r, path) in enumerate(model.columns)
                       if r == root and any(mask.bit_count() > 1 for mask in path)) >= 1)
    if restrict:
        for i, (root, path) in enumerate(model.columns):
            if root in restrict and any(mask.bit_count() > 1 for mask in path):
                cp.add(chosen[i] == 0)
    if minimize_copies:
        counts = np.asarray(matrix[N+model.cuts*T:].sum(axis=0)).ravel().astype(int)
        cp.minimize(cp_model.LinearExpr.weighted_sum(chosen, counts))
    elif diversify:
        # At the same score, prefer routes that actually use overlapping
        # replicas. In the trimmed graph, each interval serves a real read.
        forked = [
            chosen[i] for i, (r, path) in enumerate(model.columns)
            if r < 32 and any(mask.bit_count() > 1 for mask in path)
        ]
        cp.maximize(sum(forked))
    if warm_start:
        for i,(root,route) in enumerate(model.columns):
            active = model.baseline[root,model.birth[root]:model.last[root]+1]
            cp.add_hint(chosen[i], int(route == bytes(active)))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 1
    solver.parameters.random_seed = 506
    status = solver.solve(cp)
    print("integral", label, solver.status_name(status), flush=True)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return
    selected = [route for i, route in enumerate(model.columns) if solver.value(chosen[i])]
    if minimize_copies:
        print("minimum copy objective", label, solver.objective_value,
              "bound", solver.best_objective_bound, flush=True)
    ir = model.emit(selected)
    cost = ea.verify_and_score_ir(ir)
    assert cost == solver.value(score) <= cutoff
    (W / f"{label}_budget_{cost}.ir").write_text(ir)
    (W / f"{label}_routes.json").write_text(json.dumps(
        [{"root": int(r), "tiers": list(route)} for r, route in selected])+"\n")
    print("emitted", label, cost,
          "forks", [r for r, p in selected if any(mask.bit_count() >= 2 for mask in p)],
          flush=True)
    return cost


def run(seed, extra, width, cutoff, label, limit=2000, dual=None, calibrate=True,
        require_fork=False, diversify=False):
    start = time.monotonic()
    model = Model(seed, extra)
    if dual is None:
        dual = previous_dual(model)
    warm, minima = exact_prices(model, dual, width)
    preliminary = int(minima.sum() - warm @ model.cap)
    if preliminary <= cutoff * SCALE and calibrate:
        search(seed, extra, width, 80, label, warm=dual, cutoff=cutoff)
        stored = W / f"{label}_dual.npy"
        if stored.exists():
            dual = np.load(stored)
    bound, ready, truncated = enumerate_routes(model, dual, width, cutoff, limit,
                                                trim=True)
    print("budget", label, f"{bound}/{SCALE}", "routes", len(model.columns),
          "truncated roots", truncated, "seconds", round(time.monotonic()-start, 3),
          flush=True)
    if ready:
        return solve(model, cutoff, 12, label, require_fork, diversify)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("seed", type=Path)
    cli.add_argument("menu")
    cli.add_argument("label")
    cli.add_argument("--cutoff", type=int, default=665)
    cli.add_argument("--width", type=int, default=2)
    cli.add_argument("--limit", type=int, default=2000)
    cli.add_argument("--dual", type=Path)
    cli.add_argument("--fork", action="store_true")
    cli.add_argument("--diversify", action="store_true")
    args = cli.parse_args()
    run(args.seed, menu(args.seed, args.menu), args.width, args.cutoff,
        args.label, args.limit, np.load(args.dual) if args.dual else None,
        calibrate=args.dual is None, require_fork=args.fork, diversify=args.diversify)
