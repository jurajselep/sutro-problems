"""Joint Reduction-Tree (15 shapes/output) + Topological Rescheduling + Symmetry-Free 7-Tier Exact Coloring.

Key speedup in exact SSA coloring:
  Instead of nV * max_addr (~6,068) binary variables with massive within-tier permutation symmetry
  (3! * 5! * 7! * 9! * 11!), we assign each SSA interval v = [birth(v)+1, last_read(v)] to a TIER
  t in {1..7} (capacity 2*t - 1, read cost t), solving a compact 7*nV MILP, and reconstruct concrete
  addresses in {(t-1)^2+1 .. t^2} exactly via left-endpoint greedy interval coloring (exact on interval graphs).
"""
from __future__ import annotations

import itertools
import math
import random
import sys
import time
from pathlib import Path

ROOT = Path("/home/mnau/Projects/sutro-problems")
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
import matmul  # noqa: E402

ATTEMPT_DIR = Path(__file__).resolve().parents[1]
CANDIDATE_IR = ATTEMPT_DIR / "candidate" / "best_4x4.ir"
BALANCED_667_IR = ATTEMPT_DIR / "work" / "balanced_tree_667.ir"


def decompile_ir_to_dag(ir: str):
    """Extract SSA copy+mul backbone and per-output 4-product lists from a classical 4x4 IR."""
    inp_addrs, raw_ops, out_addrs = matmul._parse(ir)
    mem_ssa = {}
    mem_poly = {}
    for idx, a in enumerate(inp_addrs):
        name = f"A_{idx // 4}_{idx % 4}" if idx < 16 else f"B_{(idx - 16) // 4}_{(idx - 16) % 4}"
        mem_ssa[a] = name
        mem_poly[a] = {(idx,): 1}

    ops = []
    copy_id = 0
    add_id = 0
    for opc, oprs in raw_ops:
        if opc == "copy":
            dest, src = oprs
            copy_id += 1
            sname = mem_ssa[src]
            oname = f"c{copy_id}_{sname}"
            ops.append((opc, oname, [sname]))
            mem_ssa[dest] = oname
            mem_poly[dest] = mem_poly[src]
        else:
            dest, s1, s2 = oprs if len(oprs) == 3 else (oprs[0], oprs[0], oprs[1])
            n1, n2 = mem_ssa[s1], mem_ssa[s2]
            poly = matmul._POLYNOMIAL_BINARY[opc](mem_poly[s1], mem_poly[s2])
            if opc == "mul":
                (u, v) = next(iter(poly.keys()))
                i, k = u // 4, u % 4
                j = (v - 16) % 4
                oname = f"p_{i}_{j}_{k}"
            else:
                add_id += 1
                oname = f"s_{add_id}"
            ops.append((opc, oname, [n1, n2]))
            mem_ssa[dest] = oname
            mem_poly[dest] = poly

    rename = {}
    for idx, a in enumerate(out_addrs):
        rename[mem_ssa[a]] = f"O_{idx // 4}_{idx % 4}"
    clean_ops = [(opc, rename.get(o, o), [rename.get(x, x) for x in ins]) for opc, o, ins in ops]
    return clean_ops


def all_15_trees(leaves: list[str], out_name: str, prefix: str):
    """Yield all 15 unordered binary addition trees over 4 leaves [p0, p1, p2, p3].
    - 3 balanced (2+2) trees: (p_a + p_b) + (p_c + p_d)
    - 12 chain (3+1) trees: ((p_a + p_b) + p_c) + p_d
    """
    p0, p1, p2, p3 = leaves
    # 3 balanced (2+2) partitions of {0,1,2,3}
    balanced_pairs = [
        ((p0, p1), (p2, p3)),
        ((p0, p2), (p1, p3)),
        ((p0, p3), (p1, p2)),
    ]
    for idx, ((a, b), (c, d)) in enumerate(balanced_pairs):
        u = f"{prefix}_bL{idx}"
        v = f"{prefix}_bR{idx}"
        yield [("add", u, [a, b]), ("add", v, [c, d]), ("add", out_name, [u, v])]

    # 12 chain trees: choose unordered first pair (6 choices), then order remaining 2 leaves (2 choices)
    idxs = [0, 1, 2, 3]
    c_idx = 0
    for a_i, b_i in itertools.combinations(idxs, 2):
        rem = [x for x in idxs if x not in (a_i, b_i)]
        for c_i, d_i in [rem, rem[::-1]]:
            u = f"{prefix}_c1_{c_idx}"
            v = f"{prefix}_c2_{c_idx}"
            c_idx += 1
            yield [
                ("add", u, [leaves[a_i], leaves[b_i]]),
                ("add", v, [u, leaves[c_i]]),
                ("add", out_name, [v, leaves[d_i]]),
            ]


def solve_7tier_exact(ops, max_tier: int = 7, time_limit: float = 5.0):
    """Exact SSA address allocation via symmetry-free 7-tier MILP + greedy interval coloring."""
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import csc_matrix

    birth = {}
    last_read = {}
    nreads = {}
    for t, (_opc, out, ins) in enumerate(ops):
        for v in ins:
            if v not in birth:
                birth[v] = -1
                nreads[v] = 0
            last_read[v] = t
            nreads[v] += 1
        birth[out] = t
        nreads[out] = 0

    T = len(ops)
    for i in range(4):
        for j in range(4):
            o = f"O_{i}_{j}"
            last_read[o] = T
            nreads[o] += 1

    values = list(birth.keys())
    nV = len(values)
    K = max_tier
    nX = nV * K

    c = np.zeros(nX, dtype=float)
    for vi, v in enumerate(values):
        for ti in range(K):
            c[vi * K + ti] = nreads[v] * (ti + 1)

    # Deduplicate dominated/identical gap cliques
    gap_sets = []
    seen = set()
    for g in range(T + 1):
        lv = tuple(vi for vi, v in enumerate(values) if birth[v] < g <= last_read[v])
        if lv and lv not in seen:
            seen.add(lv)
            gap_sets.append(lv)

    row_idx = []
    col_idx = []
    vals = []
    lb = []
    ub = []
    r = 0
    for vi in range(nV):
        for ti in range(K):
            row_idx.append(r)
            col_idx.append(vi * K + ti)
            vals.append(1.0)
        lb.append(1.0)
        ub.append(1.0)
        r += 1

    for lv in gap_sets:
        for ti in range(K):
            cap = 2 * (ti + 1) - 1
            if len(lv) <= cap:
                continue
            for vi in lv:
                row_idx.append(r)
                col_idx.append(vi * K + ti)
                vals.append(1.0)
            lb.append(-np.inf)
            ub.append(float(cap))
            r += 1

    A = csc_matrix((vals, (row_idx, col_idx)), shape=(r, nX))
    res = milp(
        c=c,
        constraints=LinearConstraint(A, np.array(lb), np.array(ub)),
        bounds=Bounds(0, 1),
        integrality=np.ones(nX),
        options={"time_limit": time_limit, "mip_rel_gap": 0.0, "threads": 4},
    )
    if not res.success or res.x is None:
        return None, float("inf")

    x = np.rint(res.x).astype(int).reshape(nV, K)
    tier_of = {values[vi]: int(np.argmax(x[vi])) + 1 for vi in range(nV)}

    # Exact within-tier concrete address reconstruction via left-endpoint interval sweep
    assign = {}
    for t in range(1, K + 1):
        lo = (t - 1) * (t - 1) + 1
        hi = t * t
        free_pool = list(range(hi, lo - 1, -1))
        t_vals = [v for v in values if tier_of[v] == t]
        events = []
        for v in t_vals:
            events.append((birth[v] + 1, 1, v))   # start at birth+1
            events.append((last_read[v] + 1, 0, v))  # release at last_read+1 (before starts!)
        events.sort(key=lambda e: (e[0], e[1]))
        for _pos, kind, v in events:
            if kind == 0:
                free_pool.append(assign[v])
            else:
                assign[v] = free_pool.pop()

    return assign, int(round(res.fun))


def emit_ir(ops, assign) -> str:
    inp = [assign[f"A_{i}_{k}"] for i in range(4) for k in range(4)]
    inp += [assign[f"B_{k}_{j}"] for k in range(4) for j in range(4)]
    out = [assign[f"O_{i}_{j}"] for i in range(4) for j in range(4)]
    lines = [",".join(map(str, inp))]
    for opc, o, ins in ops:
        lines.append(f"{opc} {assign[o]},{','.join(str(assign[v]) for v in ins)}")
    lines.append(",".join(map(str, out)))
    return "\n".join(lines)


def reschedule_adds_greedy_asap(backbone_ops, tree_ops_by_out, delay_mask=None):
    """Interleave non-add backbone ops with each output's chosen 3-add tree."""
    pending_adds = []
    for out_name, tops in tree_ops_by_out.items():
        pending_adds.extend(tops)

    available = {f"A_{i}_{k}" for i in range(4) for k in range(4)} | {
        f"B_{k}_{j}" for k in range(4) for j in range(4)
    }
    done_adds = [False] * len(pending_adds)
    schedule = []

    for opc, out, ins in backbone_ops:
        schedule.append((opc, out, ins))
        available.add(out)
        progress = True
        while progress:
            progress = False
            for idx, (aop, aout, ains) in enumerate(pending_adds):
                if not done_adds[idx] and all(x in available for x in ains):
                    if delay_mask and aout in delay_mask and delay_mask[aout] > 0:
                        delay_mask[aout] -= 1
                        continue
                    schedule.append((aop, aout, ains))
                    available.add(aout)
                    done_adds[idx] = True
                    progress = True

    for idx, (aop, aout, ains) in enumerate(pending_adds):
        if not done_adds[idx]:
            schedule.append((aop, aout, ains))
            available.add(aout)
            done_adds[idx] = True
    return schedule


def main():
    base_ir = CANDIDATE_IR.read_text()
    base_score = matmul.score_4x4(base_ir)
    bal_ir = BALANCED_667_IR.read_text()
    bal_score = matmul.score_4x4(bal_ir)
    print(f"Control candidate score: {base_score}")
    print(f"Balanced-tree O_3_0 IR score: {bal_score}")

    ops = decompile_ir_to_dag(base_ir)
    _, exact_7tier = solve_7tier_exact(ops)
    print(f"7-tier exact coloring on control: {exact_7tier}")

    backbone = [op for op in ops if op[0] != "add"]
    outputs = [f"O_{i}_{j}" for i in range(4) for j in range(4)]
    trees_catalog = {}
    for i in range(4):
        for j in range(4):
            oname = f"O_{i}_{j}"
            leaves = [f"p_{i}_{j}_{k}" for k in range(4)]
            trees_catalog[oname] = list(all_15_trees(leaves, oname, f"t_{i}_{j}"))

    # Probe all 16 * 15 = 240 single-output tree replacements + random LNS pairs
    current_choice = {o: 0 for o in outputs}
    # Initialize to match asap best per output
    best_score = base_score
    best_ir = base_ir

    t0 = time.time()
    evals = 0
    rng = random.Random(42)
    while time.time() - t0 < 240.0:
        cand_choice = dict(current_choice)
        k_mut = rng.choice([1, 2, 3])
        for o in rng.sample(outputs, k_mut):
            cand_choice[o] = rng.randrange(15)
        delay = {}
        if rng.random() < 0.5:
            for o in rng.sample(outputs, rng.choice([1, 2])):
                delay[o] = rng.randint(1, 6)
        tree_map = {o: trees_catalog[o][cand_choice[o]] for o in outputs}
        cand_ops = reschedule_adds_greedy_asap(backbone, tree_map, delay)
        assign, cost = solve_7tier_exact(cand_ops, time_limit=2.0)
        evals += 1
        if cost <= best_score and assign is not None:
            ir_str = emit_ir(cand_ops, assign)
            v_cost = matmul.score_4x4(ir_str)
            if v_cost < best_score:
                best_score = v_cost
                best_ir = ir_str
                current_choice = cand_choice
                print(f"[NEW BEST] cost={best_score} at eval={evals} ({time.time()-t0:.1f}s)")
                CANDIDATE_IR.write_text(best_ir + "\n")
            elif v_cost == best_score and rng.random() < 0.3:
                current_choice = cand_choice

    print(f"Done {evals} exact 7-tier evaluations; best_score={best_score}")


if __name__ == "__main__":
    main()
