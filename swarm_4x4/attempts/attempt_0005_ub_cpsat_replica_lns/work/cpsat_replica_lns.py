"""CP-SAT + LNS Joint Optimizer for 4x4 Matmul Replica Trees, Local Scheduling & Exact Per-Tier Allocation.

Key mathematical invariant (exactness without address-permutation symmetry):
  Prefix-list coloring (`live_in_tier_le_t(g) <= t^2`) is NOT sufficient on interval graphs
  (counterexample: A1=(0,1]@U=1, B1=(0,2]@U=2, B2=(1,3]@U=2, A2=(2,3]@U=1 satisfies cumulative
  clique bounds <=1, <=2 everywhere yet is uncolorable).
  Instead, EXACT per-tier capacity:
      |{v live at gap g : tier(v) == t}| <= 2*t - 1   for all t >= 1, g in 0..T
  is BOTH necessary AND sufficient! Every single tier t induces an ordinary (non-list) interval
  graph of clique size <= 2*t - 1, which greedy left-to-right coloring sorted by birth(v)
  always colors into {(t-1)^2 + 1 .. t^2} with zero cost slack.
"""
from __future__ import annotations

import copy
import random
import sys
import time
from pathlib import Path

ROOT = Path("/home/mnau/Projects/sutro-problems")
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
import matmul
from matmul import matmul as mm
from ortools.sat.python import cp_model

ATTEMPT_DIR = Path(__file__).resolve().parents[1]
CANDIDATE_IR = ATTEMPT_DIR / "candidate" / "best_4x4.ir"


def parse_ir_to_symbolic_trace(ir_text: str):
    """Parse an IR string into symbolic SSA trace: list of (op, out_name, [in_names])."""
    input_addrs, ops, output_addrs = mm._parse(ir_text)
    mem_name = {}
    for idx, a in enumerate(input_addrs):
        if idx < 16:
            i, k = divmod(idx, 4)
            mem_name[a] = f"A_{i}_{k}"
        else:
            k, j = divmod(idx - 16, 4)
            mem_name[a] = f"B_{k}_{j}"

    trace = []
    uid = 0
    for op, oprs in ops:
        if op == "copy":
            dest, src = oprs
            sname = mem_name[src]
            uid += 1
            oname = f"c_{uid}_{sname}"
            mem_name[dest] = oname
            trace.append(("copy", oname, [sname]))
        else:
            if len(oprs) == 3:
                dest, s1, s2 = oprs
            else:
                dest, s2 = oprs
                s1 = dest
            n1, n2 = mem_name[s1], mem_name[s2]
            uid += 1
            oname = f"{op}_{uid}"
            mem_name[dest] = oname
            trace.append((op, oname, [n1, n2]))

    out_map = {}
    for idx, a in enumerate(output_addrs):
        i, j = divmod(idx, 4)
        out_map[mem_name[a]] = f"O_{i}_{j}"

    final_trace = []
    for op, oname, ins in trace:
        new_o = out_map.get(oname, oname)
        new_ins = [out_map.get(x, x) for x in ins]
        final_trace.append((op, new_o, new_ins))
    return final_trace


def compute_ssa_liveness(trace):
    """Compute birth, last_read, reads for all SSA values in trace."""
    birth = {}
    last_read = {}
    reads = {}
    T = len(trace)

    for i in range(4):
        for k in range(4):
            a = f"A_{i}_{k}"
            b = f"B_{i}_{k}"
            birth[a] = -1
            birth[b] = -1
            reads[a] = 0
            reads[b] = 0

    for t, (op, out, ins) in enumerate(trace):
        for v in ins:
            if v not in birth:
                raise ValueError(f"Unborn read {v} at t={t}")
            last_read[v] = t
            reads[v] = reads.get(v, 0) + 1
        if out in birth:
            raise ValueError(f"Duplicate SSA def {out} at t={t}")
        birth[out] = t
        reads[out] = 0

    for i in range(4):
        for j in range(4):
            o = f"O_{i}_{j}"
            if o not in birth:
                raise ValueError(f"Missing output {o}")
            last_read[o] = T
            reads[o] += 1

    vals = []
    for v, b in birth.items():
        if v not in last_read:
            if v.startswith(("A_", "B_")):
                raise ValueError(f"Unused input {v}")
            last_read[v] = min(T, b + 1)
        vals.append({
            "name": v,
            "birth": b,
            "last_read": last_read[v],
            "reads": reads[v],
        })
    return vals, T


def solve_exact_tier_cpsat(trace, max_tier: int = 7, num_workers: int = 6, time_limit: float = 5.0):
    """Exact address allocation via per-tier capacities 2*t - 1."""
    vals, T = compute_ssa_liveness(trace)
    model = cp_model.CpModel()
    x = {}
    obj_terms = []
    for idx, v in enumerate(vals):
        r = v["reads"]
        row = []
        for t in range(1, max_tier + 1):
            bv = model.NewBoolVar(f"x_{idx}_{t}")
            x[idx, t] = bv
            row.append(bv)
            if r > 0:
                obj_terms.append(r * t * bv)
        model.AddExactlyOne(row)

    for g in range(0, T + 1):
        live = [idx for idx, v in enumerate(vals) if v["birth"] < g <= v["last_read"]]
        for t in range(1, max_tier + 1):
            cap = 2 * t - 1
            if len(live) > cap:
                model.Add(sum(x[idx, t] for idx in live) <= cap)

    model.Minimize(sum(obj_terms))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = num_workers
    solver.parameters.max_time_in_seconds = time_limit
    status = solver.Solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, None
    tier_assign = {}
    for idx, v in enumerate(vals):
        for t in range(1, max_tier + 1):
            if solver.Value(x[idx, t]):
                tier_assign[v["name"]] = t
                break
    return int(solver.ObjectiveValue()), (vals, tier_assign)


def greedy_color_by_tier(vals, tier_assign):
    """Exact interval-graph greedy coloring inside each tier {(t-1)^2+1 .. t^2}."""
    addr_assign = {}
    by_tier = {}
    for v in vals:
        t = tier_assign[v["name"]]
        by_tier.setdefault(t, []).append(v)

    for t, tvals in by_tier.items():
        lo = (t - 1) ** 2 + 1
        hi = t ** 2
        avail = list(range(lo, hi + 1))
        end_at = {a: -2 for a in avail}
        for v in sorted(tvals, key=lambda item: (item["birth"], item["last_read"], item["name"])):
            for a in avail:
                if end_at[a] <= v["birth"]:
                    addr_assign[v["name"]] = a
                    end_at[a] = v["last_read"]
                    break
            else:
                raise RuntimeError(f"Tier {t} coloring overflow at {v}")
    return addr_assign


def emit_ir(trace, addr_assign) -> str:
    inp = [addr_assign[f"A_{i}_{k}"] for i in range(4) for k in range(4)]
    inp += [addr_assign[f"B_{k}_{j}"] for k in range(4) for j in range(4)]
    out = [addr_assign[f"O_{i}_{j}"] for i in range(4) for j in range(4)]
    lines = [",".join(map(str, inp))]
    for op, oname, ins in trace:
        lines.append(f"{op} {addr_assign[oname]},{','.join(str(addr_assign[v]) for v in ins)}")
    lines.append(",".join(map(str, out)))
    return "\n".join(lines)


def verify_and_maybe_save(trace, best_cost: int, best_trace, tag: str):
    """Solve exact tier allocation, reconstruct IR, score with matmul.score_4x4, and save if < 667."""
    cost, sol = solve_exact_tier_cpsat(trace, max_tier=7, num_workers=6, time_limit=5.0)
    if cost is None:
        return best_cost, best_trace, None
    addrs = greedy_color_by_tier(*sol)
    ir = emit_ir(trace, addrs)
    vscore = matmul.score_4x4(ir)
    if vscore != cost:
        raise RuntimeError(f"Mismatch between exact tier cost {cost} and scorer {vscore}!")
    if vscore < best_cost:
        best_cost = vscore
        best_trace = copy.deepcopy(trace)
        if vscore < 667:
            CANDIDATE_IR.write_text(ir + "\n")
        print(f"  *** [{tag}] NEW BEST VERIFIED SCORE: {best_cost} ***", flush=True)
    return best_cost, best_trace, vscore


def optimize_schedule_cpsat(
    trace,
    op_bounds: list[tuple[int, int]],
    upper_cost_cap: int,
    max_tier: int = 7,
    init_tiers: dict[str, int] | None = None,
    num_workers: int = 6,
    time_limit: float = 10.0,
):
    """Jointly optimize instruction positions within op_bounds[idx] = (lo, hi) AND exact tier coloring."""
    T = len(trace)
    val_names = [f"A_{i}_{k}" for i in range(4) for k in range(4)] + [
        f"B_{k}_{j}" for k in range(4) for j in range(4)
    ]
    def_op = {}
    for idx, (op, out, ins) in enumerate(trace):
        def_op[out] = idx
        val_names.append(out)
    v_to_id = {name: i for i, name in enumerate(val_names)}
    nV = len(val_names)

    reads = [0] * nV
    uses_of_val = [[] for _ in range(nV)]
    for idx, (op, out, ins) in enumerate(trace):
        for u in ins:
            uid = v_to_id[u]
            reads[uid] += 1
            uses_of_val[uid].append(idx)
    for i in range(4):
        for j in range(4):
            oid = v_to_id[f"O_{i}_{j}"]
            reads[oid] += 1

    model = cp_model.CpModel()

    pos = {}
    free_ops = []
    for idx in range(T):
        lo, hi = op_bounds[idx]
        if lo == hi:
            pos[idx] = lo
        else:
            pos[idx] = model.NewIntVar(lo, hi, f"pos_{idx}")
            model.AddHint(pos[idx], idx)
            free_ops.append(idx)

    if not free_ops:
        return None, upper_cost_cap

    def as_var(expr):
        return model.NewConstant(expr) if isinstance(expr, int) else expr

    # AllDifferent over all ops whose range overlaps free_ops
    min_free = min(op_bounds[i][0] for i in free_ops)
    max_free = max(op_bounds[i][1] for i in free_ops)
    alldiff_exprs = [
        as_var(pos[idx])
        for idx in range(T)
        if not (op_bounds[idx][1] < min_free or op_bounds[idx][0] > max_free)
    ]
    model.AddAllDifferent(alldiff_exprs)

    # Precedence constraints
    for idx, (op, out, ins) in enumerate(trace):
        for u in ins:
            if u in def_op:
                p_idx = def_op[u]
                if op_bounds[p_idx][1] >= op_bounds[idx][0]:
                    if not (isinstance(pos[p_idx], int) and isinstance(pos[idx], int)):
                        model.Add(pos[p_idx] < pos[idx])

    # Tier variables x[vid, t]
    can_hint_tiers = init_tiers is not None and all(t <= max_tier for t in init_tiers.values())
    x = {}
    obj_terms = []
    for vid, name in enumerate(val_names):
        row = []
        r = reads[vid]
        ht = init_tiers.get(name, 0) if can_hint_tiers else 0
        for t in range(1, max_tier + 1):
            bv = model.NewBoolVar(f"x_{vid}_{t}")
            x[vid, t] = bv
            row.append(bv)
            if can_hint_tiers:
                model.AddHint(bv, 1 if t == ht else 0)
            if r > 0:
                obj_terms.append(r * t * bv)
        model.AddExactlyOne(row)

    # Exact birth and last_read expressions + tight integer bounds
    birth_var = {}
    b_bounds = {}
    last_var = {}
    l_bounds = {}

    for vid, name in enumerate(val_names):
        if name in def_op:
            d = def_op[name]
            birth_var[vid] = pos[d]
            b_bounds[vid] = op_bounds[d]
        else:
            birth_var[vid] = -1
            b_bounds[vid] = (-1, -1)

        if name.startswith("O_"):
            last_var[vid] = T
            l_bounds[vid] = (T, T)
        else:
            ulist = uses_of_val[vid]
            if not ulist:
                d_end = min(T, b_bounds[vid][1] + 1)
                last_var[vid] = d_end
                l_bounds[vid] = (d_end, d_end)
            else:
                dom_lo = max(op_bounds[u][0] for u in ulist)
                dom_hi = max(op_bounds[u][1] for u in ulist)
                if dom_lo == dom_hi:
                    last_var[vid] = dom_lo
                    l_bounds[vid] = (dom_lo, dom_hi)
                else:
                    active_u = [u for u in ulist if op_bounds[u][1] >= dom_lo]
                    if len(active_u) == 1:
                        u0 = active_u[0]
                        last_var[vid] = pos[u0]
                        l_bounds[vid] = (max(dom_lo, op_bounds[u0][0]), op_bounds[u0][1])
                    else:
                        lv = model.NewIntVar(dom_lo, dom_hi, f"last_{vid}")
                        model.AddMaxEquality(lv, [as_var(pos[u]) for u in active_u])
                        model.AddHint(lv, max(ulist))
                        last_var[vid] = lv
                        l_bounds[vid] = (dom_lo, dom_hi)

    # Per-gap exact tier capacity constraints
    for g in range(0, T + 1):
        definitely_live = []
        maybe_live = []
        for vid in range(nV):
            b = birth_var[vid]
            l = last_var[vid]
            b_min, b_max = b_bounds[vid]
            l_min, l_max = l_bounds[vid]

            # Live iff b <= g - 1 and l >= g
            if b_min >= g or l_max < g:
                continue
            if b_max <= g - 1 and l_min >= g:
                definitely_live.append(vid)
            else:
                b_ok = True
                if not isinstance(b, int) and not (b_max <= g - 1):
                    b_ok = model.NewBoolVar(f"bok_{vid}_{g}")
                    model.Add(b <= g - 1).OnlyEnforceIf(b_ok)
                    model.Add(b >= g).OnlyEnforceIf(b_ok.Not())
                l_ok = True
                if not isinstance(l, int) and not (l_min >= g):
                    l_ok = model.NewBoolVar(f"lok_{vid}_{g}")
                    model.Add(l >= g).OnlyEnforceIf(l_ok)
                    model.Add(l <= g - 1).OnlyEnforceIf(l_ok.Not())

                if b_ok is True:
                    lv_bool = l_ok
                elif l_ok is True:
                    lv_bool = b_ok
                else:
                    lv_bool = model.NewBoolVar(f"live_{vid}_{g}")
                    model.AddBoolAnd([b_ok, l_ok]).OnlyEnforceIf(lv_bool)
                    model.AddBoolOr([b_ok.Not(), l_ok.Not()]).OnlyEnforceIf(lv_bool.Not())
                maybe_live.append((vid, lv_bool))

        max_possible = len(definitely_live) + len(maybe_live)
        for t in range(1, max_tier + 1):
            cap = 2 * t - 1
            if max_possible <= cap:
                continue
            terms = [x[vid, t] for vid in definitely_live]
            for vid, lv_bool in maybe_live:
                occ = model.NewBoolVar(f"occ_{vid}_{g}_{t}")
                model.AddBoolOr([lv_bool.Not(), x[vid, t].Not(), occ])
                terms.append(occ)
            model.Add(sum(terms) <= cap)

    total_cost = sum(obj_terms)
    model.Add(total_cost <= upper_cost_cap)
    model.Minimize(total_cost)

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = num_workers
    solver.parameters.max_time_in_seconds = time_limit
    status = solver.Solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, upper_cost_cap

    new_cost = int(solver.ObjectiveValue())
    order = [None] * T
    for idx in range(T):
        p = pos[idx] if isinstance(pos[idx], int) else solver.Value(pos[idx])
        order[p] = idx
    new_trace = [trace[idx] for idx in order]
    return new_trace, new_cost


def window_bounds(T: int, w_start: int, w_end: int) -> list[tuple[int, int]]:
    w_start = max(0, w_start)
    w_end = min(T, w_end)
    return [(w_start, w_end - 1) if (w_start <= i < w_end) else (i, i) for i in range(T)]


def banded_bounds(T: int, band: int) -> list[tuple[int, int]]:
    return [(max(0, i - band), min(T - 1, i + band)) for i in range(T)]


def rewrite_output_tree(trace, i: int, j: int, shape: str, perm=(0, 1, 2, 3), uid: int = 1):
    """Rewrite O_{i}_{j}'s 4-leaf addition reduction to balanced '(0+1)+(2+3)' or chain '((0+1)+2)+3'."""
    t_copy = copy.deepcopy(trace)
    out_name = f"O_{i}_{j}"
    def_map = {o: (idx, op, ins) for idx, (op, o, ins) in enumerate(t_copy)}
    add_nodes = set()
    leaves = []

    def collect(v):
        if v in def_map and def_map[v][1] == "add":
            add_nodes.add(v)
            for ch in def_map[v][2]:
                collect(ch)
        else:
            leaves.append(v)

    collect(out_name)
    if len(leaves) != 4 or len(add_nodes) != 3:
        return None, 0
    use_cnt = {}
    for _, _, ins in t_copy:
        for u in ins:
            use_cnt[u] = use_cnt.get(u, 0) + 1
    if not all(use_cnt.get(a, 0) == 1 for a in add_nodes if a != out_name):
        return None, 0

    leaves.sort(key=lambda v: def_map[v][0] if v in def_map else -1)
    ord_leaves = [leaves[p] for p in perm]
    filtered = [item for item in t_copy if item[1] not in add_nodes]

    if shape == "balanced":
        sL = f"bL_{i}_{j}_{uid}"
        sR = f"bR_{i}_{j}_{uid}"
        f_idx = {o: idx for idx, (_, o, _) in enumerate(filtered)}
        pL = max(f_idx[ord_leaves[0]], f_idx[ord_leaves[1]]) + 1
        filtered.insert(pL, ("add", sL, [ord_leaves[0], ord_leaves[1]]))
        f_idx = {o: idx for idx, (_, o, _) in enumerate(filtered)}
        pR = max(f_idx[ord_leaves[2]], f_idx[ord_leaves[3]]) + 1
        filtered.insert(pR, ("add", sR, [ord_leaves[2], ord_leaves[3]]))
        f_idx = {o: idx for idx, (_, o, _) in enumerate(filtered)}
        pO = max(f_idx[sL], f_idx[sR]) + 1
        filtered.insert(pO, ("add", out_name, [sL, sR]))
        return filtered, pO
    else:
        s1 = f"c1_{i}_{j}_{uid}"
        s2 = f"c2_{i}_{j}_{uid}"
        f_idx = {o: idx for idx, (_, o, _) in enumerate(filtered)}
        p1 = max(f_idx[ord_leaves[0]], f_idx[ord_leaves[1]]) + 1
        filtered.insert(p1, ("add", s1, [ord_leaves[0], ord_leaves[1]]))
        f_idx = {o: idx for idx, (_, o, _) in enumerate(filtered)}
        p2 = max(f_idx[s1], f_idx[ord_leaves[2]]) + 1
        filtered.insert(p2, ("add", s2, [s1, ord_leaves[2]]))
        f_idx = {o: idx for idx, (_, o, _) in enumerate(filtered)}
        pO = max(f_idx[s2], f_idx[ord_leaves[3]]) + 1
        filtered.insert(pO, ("add", out_name, [s2, ord_leaves[3]]))
        return filtered, pO


def mutate_replica_or_tree(trace, rng: random.Random):
    """Neighborhood mutations returning (mutated_trace, focus_idx)."""
    t_copy = copy.deepcopy(trace)
    choice = rng.choice(["balanced_add", "split_input_uses", "merge_copy", "evacuate_input", "swap_indep_muls"])

    if choice == "balanced_add":
        i, j = rng.randrange(4), rng.randrange(4)
        shape = "balanced" if rng.random() < 0.65 else "chain"
        perm = list(range(4))
        if rng.random() < 0.5:
            a, b = rng.sample(range(4), 2)
            perm[a], perm[b] = perm[b], perm[a]
        res, focus = rewrite_output_tree(t_copy, i, j, shape, tuple(perm), rng.randrange(100000, 999999))
        if res is not None:
            return res, focus

    elif choice == "split_input_uses":
        uses = {}
        for idx, (op, o, ins) in enumerate(t_copy):
            for u in ins:
                uses.setdefault(u, []).append(idx)
        cands = [v for v, ulist in uses.items() if len(ulist) >= 2 and v.startswith(("A_", "B_", "c_"))]
        if cands:
            v = rng.choice(cands)
            ulist = uses[v]
            split_pos = rng.randint(0, len(ulist) - 1)
            end_pos = rng.randint(split_pos + 1, len(ulist))
            target_uses = set(ulist[split_pos:end_pos])
            insert_at = ulist[split_pos]
            new_c = f"c_jit_{rng.randrange(100000, 999999)}_{v}"
            for u_idx in target_uses:
                op, o, ins = t_copy[u_idx]
                t_copy[u_idx] = (op, o, [new_c if x == v else x for x in ins])
            t_copy.insert(insert_at, ("copy", new_c, [v]))
            return t_copy, insert_at

    elif choice == "evacuate_input":
        in_cands = [f"A_{i}_{k}" for i in range(4) for k in range(4)] + [
            f"B_{k}_{j}" for k in range(4) for j in range(4)
        ]
        v = rng.choice(in_cands)
        uses = [idx for idx, (_, _, ins) in enumerate(t_copy) if v in ins]
        if len(uses) >= 2:
            evac_c = f"c_evac_{rng.randrange(100000, 999999)}_{v}"
            ins_pos = rng.choice([0, uses[0] + 1])
            later = [u for u in uses if u >= ins_pos and u != uses[0]]
            if later:
                for u_idx in later:
                    op, o, ins = t_copy[u_idx]
                    t_copy[u_idx] = (op, o, [evac_c if x == v else x for x in ins])
                at = min(ins_pos, min(later))
                t_copy.insert(at, ("copy", evac_c, [v]))
                return t_copy, at

    elif choice == "merge_copy":
        copy_indices = [idx for idx, (op, o, _) in enumerate(t_copy) if op == "copy" and not o.startswith("O_")]
        if copy_indices:
            c_idx = rng.choice(copy_indices)
            _, c_out, [c_src] = t_copy[c_idx]
            t_copy.pop(c_idx)
            for idx, (op, o, ins) in enumerate(t_copy):
                if c_out in ins:
                    t_copy[idx] = (op, o, [c_src if x == c_out else x for x in ins])
            return t_copy, c_idx

    elif choice == "swap_indep_muls":
        # Pick an output or copy and defer/advance it across independent ops
        idx = rng.randrange(len(t_copy))
        return t_copy, idx

    return t_copy, rng.randrange(len(t_copy))


def main():
    t_start = time.perf_counter()
    seed_667 = (ROOT / "matmul" / "submissions" / "best_667.ir").read_text()
    seed_675 = (ROOT / "matmul" / "submissions" / "best_675.ir").read_text()

    trace_667 = parse_ir_to_symbolic_trace(seed_667)
    trace_675 = parse_ir_to_symbolic_trace(seed_675)
    c667, sol667 = solve_exact_tier_cpsat(trace_667, max_tier=7)
    addr667 = greedy_color_by_tier(*sol667)
    ver667 = matmul.score_4x4(emit_ir(trace_667, addr667))
    vals667, T667 = compute_ssa_liveness(trace_667)
    peak_gaps = [
        g for g in range(T667 + 1) if sum(1 for v in vals667 if v["birth"] < g <= v["last_read"]) >= 37
    ]
    print(f"[Init] best_667 exact tier CP-SAT={c667}, verified={ver667}, peak_live>=37 gaps={peak_gaps}", flush=True)

    best_trace = copy.deepcopy(trace_667)
    best_cost = ver667
    init_tiers = sol667[1]

    # Phase 1A: Targeted & Global Banded CP-SAT Schedule + Exact Tier Optimization on best_667
    print("[Phase 1A] Global banded & peak-targeted joint CP-SAT schedule + tier optimization...", flush=True)
    # 1) Try eliminating peak_live=37 (max_tier=6) via window around peak_gaps and global band=12
    for pg in peak_gaps:
        for width in (32, 46):
            ws = max(0, pg - width // 2)
            we = min(len(best_trace), ws + width)
            cand_t, cand_c = optimize_schedule_cpsat(
                best_trace, window_bounds(len(best_trace), ws, we), best_cost, max_tier=6, num_workers=6, time_limit=12.0
            )
            if cand_t is not None:
                print(f"  [PeakWindow {ws}:{we} max_tier=6] feasible cost={cand_c}!", flush=True)
                best_cost, best_trace, _ = verify_and_maybe_save(cand_t, best_cost, best_trace, f"peak_win_{ws}_{we}")

    cand_t, cand_c = optimize_schedule_cpsat(
        best_trace, banded_bounds(len(best_trace), 12), best_cost, max_tier=6, num_workers=6, time_limit=20.0
    )
    if cand_t is not None:
        print(f"  [GlobalBand=12 max_tier=6] feasible cost={cand_c}!", flush=True)
        best_cost, best_trace, _ = verify_and_maybe_save(cand_t, best_cost, best_trace, "global_band12_t6")

    # 2) Global banded optimization with max_tier=7 (warm-started from current best!)
    _, cur_sol = solve_exact_tier_cpsat(best_trace, max_tier=7)
    cand_t, cand_c = optimize_schedule_cpsat(
        best_trace,
        banded_bounds(len(best_trace), 10),
        best_cost,
        max_tier=7,
        init_tiers=cur_sol[1],
        num_workers=6,
        time_limit=22.0,
    )
    if cand_t is not None and cand_c <= best_cost:
        best_cost, best_trace, vsc = verify_and_maybe_save(cand_t, best_cost, best_trace, "global_band10_t7")
        print(f"  [GlobalBand=10 max_tier=7] score={vsc}", flush=True)

    # 3) Sliding windows width=32, step=12 across full trace
    cur_trace = copy.deepcopy(best_trace)
    for ws in range(0, len(cur_trace), 12):
        if time.perf_counter() - t_start > 130:
            break
        we = min(len(cur_trace), ws + 32)
        _, c_sol = solve_exact_tier_cpsat(cur_trace, max_tier=7)
        cand_t, cand_c = optimize_schedule_cpsat(
            cur_trace,
            window_bounds(len(cur_trace), ws, we),
            best_cost,
            max_tier=7,
            init_tiers=c_sol[1],
            num_workers=6,
            time_limit=7.0,
        )
        if cand_t is not None and cand_c <= best_cost:
            best_cost, best_trace, vsc = verify_and_maybe_save(cand_t, best_cost, best_trace, f"slide_{ws}_{we}")
            cur_trace = cand_t

    # Phase 1B: Systematic sweep of all 16 single-output (2+2) balanced trees + local CP-SAT rescheduling
    print("[Phase 1B] Systematic 16-output (2+2) balanced-tree + CP-SAT window sweep...", flush=True)
    uid_seq = 1000
    for i in range(4):
        for j in range(4):
            if time.perf_counter() - t_start > 210:
                break
            uid_seq += 1
            rew, focus = rewrite_output_tree(best_trace, i, j, "balanced", (0, 1, 2, 3), uid_seq)
            if rew is None:
                continue
            c0, s0 = solve_exact_tier_cpsat(rew, max_tier=7, num_workers=6, time_limit=3.0)
            if c0 is not None and c0 <= best_cost + 4:
                ws = max(0, focus - 20)
                we = min(len(rew), focus + 12)
                cand_t, cand_c = optimize_schedule_cpsat(
                    rew,
                    window_bounds(len(rew), ws, we),
                    best_cost,
                    max_tier=7,
                    init_tiers=s0[1] if c0 <= best_cost else None,
                    num_workers=6,
                    time_limit=6.0,
                )
                if cand_t is not None and cand_c <= best_cost:
                    best_cost, best_trace, vsc = verify_and_maybe_save(
                        cand_t, best_cost, best_trace, f"bal_O_{i}_{j}"
                    )
                    print(f"  O[{i},{j}] balanced + reschedule -> {vsc}", flush=True)

    # Phase 2: LNS over replica/evacuation/staging splits, merges & balanced trees + focused CP-SAT polish
    print("[Phase 2] LNS over replica/evacuation/staging copy trees + focused CP-SAT window polish...", flush=True)
    rng = random.Random(20261125)
    it = 0
    while time.perf_counter() - t_start < 380:
        it += 1
        base = best_trace if rng.random() < 0.88 else trace_675
        cand, focus = mutate_replica_or_tree(base, rng)
        if rng.random() < 0.35:
            cand, focus2 = mutate_replica_or_tree(cand, rng)
            focus = (focus + focus2) // 2

        cost, sol = solve_exact_tier_cpsat(cand, max_tier=7, num_workers=6, time_limit=2.5)
        if cost is None or cost > best_cost + 4:
            continue
        if cost < best_cost:
            best_cost, best_trace, _ = verify_and_maybe_save(cand, best_cost, best_trace, f"lns_direct_{it}")

        # Focus CP-SAT reschedule window around the mutation site
        ws = max(0, min(len(cand) - 28, focus - 14))
        we = min(len(cand), ws + 28)
        cand2, cost2 = optimize_schedule_cpsat(
            cand,
            window_bounds(len(cand), ws, we),
            best_cost,
            max_tier=7,
            init_tiers=sol[1] if cost <= best_cost else None,
            num_workers=6,
            time_limit=5.5,
        )
        if cand2 is not None and cost2 <= best_cost:
            prev_best = best_cost
            best_cost, best_trace, vsc = verify_and_maybe_save(cand2, best_cost, best_trace, f"lns_polish_{it}")
            if vsc == prev_best and rng.random() < 0.5:
                # Neutral equal-cost drift (as in best_63639!) frees live-interval capacity for subsequent steps
                best_trace = copy.deepcopy(cand2)

        if it % 25 == 0:
            print(f"  [LNS iter={it}, elapsed={time.perf_counter() - t_start:.1f}s] best_cost={best_cost}", flush=True)

    print(f"[Done] Best verified score: {best_cost} (elapsed {time.perf_counter() - t_start:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
