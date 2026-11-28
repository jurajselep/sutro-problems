"""Exact allocation with a no-good on the tier-one arithmetic-cut occupancy."""
from collections import Counter
from pathlib import Path
import argparse
from random import Random
from time import monotonic

from check_archive import records
from exact_alloc import (
    Bounds, LinearConstraint, TIER_CAPS_8, addr_cost, color_tiers_fast, coo_matrix,
    decompile_semantics, emit_ir_from_ssa, extract_liveness_and_cliques, linprog,
    milp, np, parse_ir_to_ssa, verify_and_score_ir, vstack,
)


def live_at_arithmetic(prog, n, birth, end):
    cuts = [i for i, op in enumerate(prog.ops, 1) if op.code != "copy"]
    return [tuple(k for k in cuts if birth[v] < k <= end[v]) for v in range(n)]


def solve(ir, seconds):
    prog, addresses = parse_ir_to_ssa(ir)
    n, birth, end, reads, cliques, _ = extract_liveness_and_cliques(prog)
    tags = decompile_semantics(prog)
    visible = live_at_arithmetic(prog, n, birth, end)
    original = {cut: tags[v] for v in range(n) if addresses[v] == 1 for cut in visible[v]}
    # Count matching live labels, and penalize occupation of formerly empty cuts.
    # At most one tier-one interval covers any cut. The match expression attains
    # its maximum exactly when every cut retains its original live occupant.
    match = np.zeros(n * 8, dtype=np.int64)
    for v in range(n):
        for cut in visible[v]:
            if cut not in original:
                match[8*v] -= 1
            elif tags[v] == original[cut]:
                match[8*v] += 1
    rows = []
    cols = []
    data = []
    upper = []
    for clique in cliques:
        for ti, cap in enumerate(TIER_CAPS_8):
            if len(clique) <= cap:
                continue
            rows.extend([len(upper)] * len(clique))
            cols.extend(8*v + ti for v in clique)
            data.extend([1] * len(clique))
            upper.append(cap)
    for col in np.flatnonzero(match):
        rows.append(len(upper))
        cols.append(col)
        data.append(match[col])
    upper.append(len(original)-1)
    ub = coo_matrix((data, (rows, cols)), shape=(len(upper), n*8)).tocsc()
    eq = coo_matrix((np.ones(n*8), (np.repeat(np.arange(n), 8), np.arange(n*8))),
                    shape=(n,n*8)).tocsc()
    objective = (np.array(reads)[:,None]*np.arange(1,9)).reshape(-1)
    lp = linprog(objective, A_ub=ub, b_ub=upper, A_eq=eq, b_eq=np.ones(n),
                 bounds=(0, None), method="highs")
    if lp.status == 2:
        return "lp_infeasible", None
    if not lp.success:
        return "lp_open", None
    scale = 4096
    dual = np.maximum(0, np.rint(-scale*lp.ineqlin.marginals)).astype(np.int64)
    reduced = objective*scale + (ub.T @ dual)
    if int(reduced.reshape(n,8).min(axis=1).sum() - dual @ upper) > 665*scale:
        return "dual", None
    x = lp.x.reshape(n,8)
    if float(lp.fun) > 665 or np.max(np.abs(x-x.round())) > 1e-7:
        system = vstack([eq, ub, objective[None,:]], format="csc")
        result = milp(objective, integrality=np.ones(n*8), bounds=Bounds(0,1),
                      constraints=LinearConstraint(system, np.r_[np.ones(n), np.zeros(len(upper)-1), -np.inf, 0],
                                                   np.r_[np.ones(n), upper, 665]),
                      options={"time_limit": seconds})
        if result.status == 2:
            return "integer_infeasible", None
        if result.x is None:
            return "integer_open", None
        x = result.x.reshape(n,8)
    tier = list(x.argmax(axis=1)+1)
    assignment = color_tiers_fast(n, birth, end, reads, tier)
    alt = emit_ir_from_ssa(prog, assignment)
    score = verify_and_score_ir(alt)
    assert score <= 665
    new = {cut: tags[v] for v in range(n) if assignment[v] == 1 for cut in visible[v]}
    assert new != original
    return str(score), alt


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("archive")
    parser.add_argument("prefix")
    parser.add_argument("--limit", type=int, default=100)
    parser.add_argument("--seconds", type=float, default=60)
    args = parser.parse_args()
    opts = [(v, ir) for _, v, kind, ir in records(args.archive) if kind == "V"]
    Random(183).shuffle(opts)
    counts = Counter()
    start = monotonic()
    for vertex, ir in opts[:args.limit]:
        if monotonic()-start >= args.seconds:
            break
        status, alt = solve(ir, .9)
        counts[status] += 1
        if alt is not None:
            prefix = Path(f"{args.prefix}.{vertex}")
            Path(f"{prefix}.original.ir").write_text(ir)
            Path(f"{prefix}.alternate.ir").write_text(alt)
            if int(status) < 665:
                print("exit", vertex, status, prefix, flush=True)
                break
        if sum(counts.values()) % 10 == 0:
            print(dict(counts), flush=True)
    print("finished", dict(counts), flush=True)
