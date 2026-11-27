"""Prepare copy routes and capacity prices, then exactly recolor the compiled shortlist."""
import argparse
import itertools
import json
import multiprocessing as mp
import os
from pathlib import Path
import sys
import time

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
W = Path(__file__).resolve().parent
ROOT = W.parents[2]
sys.path.insert(0, str(next(ROOT.glob("attempts/attempt_0009*/work"))))
import exact_alloc as ea
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, eye, kron

INPUT = next(ROOT.glob("attempts/attempt_0040*/work/best_early_outer.ir"))
SCALE = 4096
STRIDE = 160
ARITHMETIC = 150


def prepare(source, price_count, order_seed):
    pg, physical = ea.parse_ir_to_ssa(source.read_text())
    ea.decompile_semantics(pg)
    root_of = {i: i for i in range(32)}
    routes = [{"birth": 0, "ops": [], "uses": [], "id": i} for i in range(32)]
    arithmetic = []
    for op in pg.ops:
        gap = len(arithmetic)
        if op.code == "copy":
            r = root_of[op.srcs[0]]
            root_of[op.dest] = r
            routes[r]["ops"].append((gap, op.dest, op.srcs[0]))
        else:
            for j, src in enumerate(op.srcs):
                routes[root_of[src]]["uses"].append((gap, j, src))
            root_of[op.dest] = len(routes)
            routes.append({"birth": gap * STRIDE + ARITHMETIC, "ops": [],
                           "uses": [], "id": op.dest})
            arithmetic.append((op.code, op.dest))
    exit_gap = len(arithmetic)
    for j, src in enumerate(pg.outputs):
        routes[root_of[src]]["uses"].append((exit_gap, j, src))

    by_gap = {}
    for op in pg.ops:
        if op.code == "copy":
            r = root_of[op.dest]
            g = next(g for g, d, _ in routes[r]["ops"] if d == op.dest)
            by_gap.setdefault(g, []).append(r)
    rng = np.random.default_rng(order_seed)
    order = list(range(len(routes))) if not order_seed else list(map(int, rng.permutation(len(routes))))
    # Give every gap its own order while preserving each seed copy sequence.
    orders = []
    for g in range(exit_gap + 1):
        sequence = by_gap.get(g, [])
        assert len(sequence) == len(set(sequence))
        chosen = order.copy()
        for i, r in zip(sorted(map(order.index, sequence)), sequence):
            chosen[i] = r
        orders.append({r: i + 1 for i, r in enumerate(chosen)})

    records = [None] * (32 + len(pg.ops))
    clocks = sorted([r["birth"] for r in routes if r["birth"]]
                    + [g * STRIDE + orders[g][r] for g, rs in by_gap.items() for r in rs]
                    + [exit_gap * STRIDE + ARITHMETIC])
    for r, route in enumerate(routes):
        ids = [route["id"]] + [d for g, d, s in route["ops"]]
        route["rank"] = [order_at_gap[r] for order_at_gap in orders]
        route["copies"] = [(g, ids.index(s)) for g, d, s in route["ops"]]
        route["leaves"] = [(g, j, ids.index(s)) for g, j, s in route["uses"]]
        starts = [route["birth"]] + [g * STRIDE + route["rank"][g] for g, _ in route["copies"]]
        ends, weights = starts.copy(), [0] * len(starts)
        for g, parent in route["copies"]:
            ends[parent] = max(ends[parent], g * STRIDE + route["rank"][g])
            weights[parent] += 1
        for g, j, parent in route["leaves"]:
            ends[parent] = max(ends[parent], g * STRIDE + ARITHMETIC)
            weights[parent] += 1
        for v, b, e, w in zip(ids, starts, ends, weights):
            assert b < e
            records[v] = b, e, w

    tiers = 8
    caps = 2 * np.arange(tiers) + 1
    rs, cs = [], []
    for i, (b, e, w) in enumerate(records):
        for row, g in enumerate(clocks):
            if b < g <= e:
                rs.extend(row * tiers + j for j in range(tiers))
                cs.extend(i * (tiers + 1) + j for j in range(tiers))
    A = coo_matrix((np.ones(len(rs)), (rs, cs)),
                   shape=(len(clocks) * tiers, len(records) * (tiers + 1))).tocsc()
    E = kron(eye(len(records)), np.ones((1, tiers + 1)), format="csc")
    c = (np.array([w for _, _, w in records])[:, None] * np.arange(1, tiers + 2)).ravel()
    ub = np.tile(caps, len(clocks))
    prices = []
    for i in range(price_count):
        # Select nearby dual optima by perturbing capacity RHS. Any nonnegative
        # capacity prices remain a lower bound for the unperturbed problem.
        jitter = rng.uniform(-0.005, 0.005, size=len(ub)) if i else 0
        lp = linprog(c, A_ub=A, b_ub=ub+jitter, A_eq=E, b_eq=np.ones(len(records)),
                     bounds=(0, None), method="highs")
        assert lp.success
        prices.append(np.maximum(0, np.rint(-lp.ineqlin.marginals * SCALE)).astype(int).reshape(-1, tiers))
        if i == 0:
            print(f"seed LP tier bound={lp.fun:.6f}", flush=True)

    tag = f"layout{order_seed}"
    (W/f"{tag}.json").write_text(json.dumps(dict(routes=routes, arithmetic=arithmetic)))
    with (W/f"{tag}.data").open("w") as f:
        print(len(routes), len(clocks), len(prices), tiers, file=f)
        print(*clocks, file=f)
        for p in prices:
            for row in p:
                print(*row, file=f)
        for r, route in enumerate(routes):
            high = r < 32 and physical[r] > 16
            print(len(route["rank"]), *route["rank"], route["birth"], int(high),
                  len(route["copies"]), len(route["leaves"]), file=f)
            for a in route["copies"]:
                print(*a, file=f)
            for g, _, p in route["leaves"]:
                print(g, p, file=f)


def load_job(line):
    tokens = iter(map(int, line.split()))
    lb = next(tokens)
    changes = {}
    while (r := next(tokens, -1)) != -1:
        n, m = next(tokens), next(tokens)
        copies = [(next(tokens), next(tokens)) for _ in range(n)]
        leaves = [next(tokens) for _ in range(m)]
        changes[r] = copies, leaves
    return lb, changes


def build(changes):
    routes, basis = DATA["routes"], DATA["arithmetic"]
    events = [[g * STRIDE + ARITHMETIC, code, d, [None, None]]
              for g, (code, d) in enumerate(basis)]
    outputs = [None] * 16
    fresh = 512
    for r, route in enumerate(routes):
        copies, leaves = changes.get(r, (route["copies"], [p for _, _, p in route["leaves"]]))
        ids = [route["id"]] + list(range(fresh, fresh + len(copies)))
        fresh += len(copies)
        for i, (g, parent) in enumerate(copies, 1):
            events.append([g * STRIDE + route["rank"][g], "copy", ids[i], [ids[parent]]])
        for (g, j, _), p in zip(route["leaves"], leaves, strict=True):
            if g == len(basis):
                outputs[j] = ids[p]
            else:
                events[g][3][j] = ids[p]
    events.sort()
    pg = ea.SSAProgram([ea.SSAOp(code, d, tuple(s)) for _, code, d, s in events], tuple(outputs))
    result = ea.canonicalize_ssa(pg)
    assert len(result.ops) == len(events)
    return result


def test(job):
    line, tier, time_limit, cutoff = job
    lb, changes = load_job(line)
    pg = build(changes)
    assn, cost, optimal = ea.solve_tier_exact(pg, max_tier=tier, time_limit=time_limit, cutoff=cutoff)
    ir = ea.emit_ir_from_ssa(pg, assn) if assn else None
    if ir:
        assert ea.verify_and_score_ir(ir) == cost
    return lb, changes, cost, optimal, ir


def recolor(order, shortlist, limit, n, tier, time_limit, cutoff):
    global DATA
    DATA = json.loads((W/f"layout{order}.json").read_text())
    pg = build({})
    control, cost, optimum = ea.solve_tier_exact(pg, max_tier=tier, time_limit=10)
    assert control and optimum
    ir = ea.emit_ir_from_ssa(pg, control)
    assert cost == ea.verify_and_score_ir(ir)
    print(f"exact and canonical seed score={cost}", flush=True)
    (W/"control.ir").write_text(ir)
    seen = set()
    jobs = []
    for line in itertools.islice(shortlist.open(), limit):
        _, changes = load_job(line)
        pg = build(changes)
        key = tuple(pg.ops), pg.outputs
        if key in seen:
            continue
        seen.add(key)
        jobs.append((line,tier,time_limit,cutoff))
    start = time.monotonic()
    best = float("inf")
    with mp.Pool(n) as pool, shortlist.with_suffix(".jsonl").open("w") as log:
        for i, (lb, changes, cost, optimal, ir) in enumerate(pool.imap_unordered(test, jobs, chunksize=2), 1):
            log.write(json.dumps(dict(lb=lb/SCALE, changes=changes, cost=cost, optimal=optimal, witness=bool(ir)))+"\n")
            log.flush()
            if ir and cost < best:
                best = cost
                print(f"trial {i} score={cost} optimal={optimal} changes={changes}", flush=True)
                (shortlist.with_suffix(".ir")).write_text(ir)
                if cost < 667:
                    (W/"improved.ir").write_text(ir)
    print(f"exact pipeline evaluated {len(jobs)} distinct schedules in {time.monotonic()-start:.3f}s", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--source", type=Path, default=INPUT)
    p.add_argument("--prepare", action="store_true")
    p.add_argument("--prices", type=int, default=12)
    p.add_argument("--order", type=int, default=0)
    p.add_argument("--shortlist", type=Path, default=W/"pairs.txt")
    p.add_argument("--limit", type=int, default=10000)
    p.add_argument("--workers", type=int, default=2)
    p.add_argument("--tier", type=int, default=8)
    p.add_argument("--time", type=float, default=0.25)
    p.add_argument("--cutoff", type=int, default=668)
    a = p.parse_args()
    if a.prepare:
        prepare(a.source, a.prices, a.order)
    else:
        recolor(a.order,a.shortlist,a.limit,a.workers,a.tier,a.time,a.cutoff)
