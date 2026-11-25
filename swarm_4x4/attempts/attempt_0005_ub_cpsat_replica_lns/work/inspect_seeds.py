from __future__ import annotations
import sys
import math
import time
from pathlib import Path

ROOT = Path("/home/mnau/Projects/sutro-problems")
sys.path.insert(0, str(ROOT))
import matmul
from matmul import matmul as mm
from ortools.sat.python import cp_model

def parse_ir_to_ssa(ir_text: str):
    input_addrs, ops, output_addrs = mm._parse(ir_text)
    # Track symbolic identity + SSA value IDs
    # Inputs 0..15: A[i,k], 16..31: B[k,j]
    mem_vid = {}
    mem_sym = {}
    ssa_vals = []  # list of dicts: {id, kind, sym, birth, last_read, reads, init_addr}

    for idx, a in enumerate(input_addrs):
        if idx < 16:
            i, k = divmod(idx, 4)
            name = f"A[{i},{k}]"
        else:
            k, j = divmod(idx - 16, 4)
            name = f"B[{k},{j}]"
        vid = len(ssa_vals)
        ssa_vals.append({
            "id": vid,
            "kind": "input",
            "sym": name,
            "birth": -1,
            "last_read": -1,
            "reads": 0,
            "orig_addr": a,
            "src_vids": [],
        })
        mem_vid[a] = vid
        mem_sym[a] = name

    ssa_ops = []  # (t, op, out_vid, [in_vids], sym)
    for t, (op, oprs) in enumerate(ops):
        if op == "copy":
            dest, src = oprs
            sv = mem_vid[src]
            ssa_vals[sv]["last_read"] = t
            ssa_vals[sv]["reads"] += 1
            sym = mem_sym[src]
            vid = len(ssa_vals)
            ssa_vals.append({
                "id": vid,
                "kind": "copy",
                "sym": sym,
                "birth": t,
                "last_read": -1,
                "reads": 0,
                "orig_addr": dest,
                "src_vids": [sv],
            })
            mem_vid[dest] = vid
            mem_sym[dest] = sym
            ssa_ops.append((t, "copy", vid, [sv], sym))
        else:
            if len(oprs) == 3:
                dest, s1, s2 = oprs
            else:
                dest, s2 = oprs
                s1 = dest
            v1, v2 = mem_vid[s1], mem_vid[s2]
            ssa_vals[v1]["last_read"] = t
            ssa_vals[v1]["reads"] += 1
            ssa_vals[v2]["last_read"] = t
            ssa_vals[v2]["reads"] += 1
            sym1, sym2 = mem_sym[s1], mem_sym[s2]
            if op == "mul":
                sym = f"({sym1}*{sym2})"
            elif op == "add":
                sym = f"({sym1}+{sym2})"
            else:
                sym = f"({sym1}-{sym2})"
            vid = len(ssa_vals)
            ssa_vals.append({
                "id": vid,
                "kind": op,
                "sym": sym,
                "birth": t,
                "last_read": -1,
                "reads": 0,
                "orig_addr": dest,
                "src_vids": [v1, v2],
            })
            mem_vid[dest] = vid
            mem_sym[dest] = sym
            ssa_ops.append((t, op, vid, [v1, v2], sym))

    T = len(ops)
    out_vids = []
    for idx, a in enumerate(output_addrs):
        ov = mem_vid[a]
        ssa_vals[ov]["last_read"] = T
        ssa_vals[ov]["reads"] += 1
        out_vids.append(ov)

    return ssa_vals, ssa_ops, out_vids, T

def solve_exact_tier_cpsat(ssa_vals, T, max_tier=7):
    t0 = time.perf_counter()
    model = cp_model.CpModel()
    nV = len(ssa_vals)
    # x[v, t] for t in 1..max_tier
    x = {}
    obj_terms = []
    for v in ssa_vals:
        vid = v["id"]
        r = v["reads"]
        row = []
        for t in range(1, max_tier + 1):
            bv = model.NewBoolVar(f"x_{vid}_{t}")
            x[vid, t] = bv
            row.append(bv)
            if r > 0:
                obj_terms.append(r * t * bv)
        model.AddExactlyOne(row)

    for g in range(0, T + 1):
        live = [v["id"] for v in ssa_vals if v["birth"] < g <= v["last_read"]]
        for t in range(1, max_tier + 1):
            cap = 2 * t - 1
            if len(live) > cap:
                model.Add(sum(x[vid, t] for vid in live) <= cap)

    model.Minimize(sum(obj_terms))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 6
    status = solver.Solve(model)
    dt = time.perf_counter() - t0
    assert status == cp_model.OPTIMAL, f"Status: {status}"
    tier_assign = {}
    for v in ssa_vals:
        vid = v["id"]
        for t in range(1, max_tier + 1):
            if solver.Value(x[vid, t]):
                tier_assign[vid] = t
                break
    return int(solver.ObjectiveValue()), tier_assign, dt

def greedy_color_by_tier(ssa_vals, tier_assign):
    addr_assign = {}
    by_tier = {}
    for v in ssa_vals:
        t = tier_assign[v["id"]]
        by_tier.setdefault(t, []).append(v)
    for t, vals in by_tier.items():
        lo = (t - 1) ** 2 + 1
        hi = t ** 2
        avail_addrs = list(range(lo, hi + 1))
        # Sort by (birth, last_read)
        vals_sorted = sorted(vals, key=lambda v: (v["birth"], v["last_read"], v["id"]))
        # Track end time of each address
        end_at_addr = {a: -2 for a in avail_addrs}
        for v in vals_sorted:
            placed = False
            for a in avail_addrs:
                # Previous interval had birth_prev < g <= end_prev.
                # New interval has birth_new < g <= end_new.
                # Disjoint iff end_prev <= birth_new!
                if end_at_addr[a] <= v["birth"]:
                    addr_assign[v["id"]] = a
                    end_at_addr[a] = v["last_read"]
                    placed = True
                    break
            assert placed, f"Failed to color tier {t} at birth {v['birth']}!"
    return addr_assign

def emit_ir_from_ssa(ssa_vals, ssa_ops, out_vids, addr_assign):
    inp = [addr_assign[vid] for vid in range(32)]
    lines = [",".join(map(str, inp))]
    for t, op, out_vid, in_vids, _ in ssa_ops:
        lines.append(f"{op} {addr_assign[out_vid]},{','.join(str(addr_assign[iv]) for iv in in_vids)}")
    lines.append(",".join(str(addr_assign[ov]) for ov in out_vids))
    return "\n".join(lines)

def inspect(name, path):
    ir_text = Path(path).read_text()
    orig_score = matmul.score_4x4(ir_text)
    ssa_vals, ssa_ops, out_vids, T = parse_ir_to_ssa(ir_text)
    obj, tier_assign, dt = solve_exact_tier_cpsat(ssa_vals, T)
    addr_assign = greedy_color_by_tier(ssa_vals, tier_assign)
    re_ir = emit_ir_from_ssa(ssa_vals, ssa_ops, out_vids, addr_assign)
    re_score = matmul.score_4x4(re_ir)
    live_counts = [sum(1 for v in ssa_vals if v["birth"] < g <= v["last_read"]) for g in range(T + 1)]
    max_live = max(live_counts)
    peak_gaps = [g for g, c in enumerate(live_counts) if c >= 36]
    print(f"=== {name} ===")
    print(f"orig_score={orig_score}, cpsat_obj={obj} ({dt*1000:.1f} ms), reconstructed_score={re_score}")
    print(f"n_ops={T}, n_vals={len(ssa_vals)}, max_live={max_live}, gaps>=36: {[(g, live_counts[g]) for g in peak_gaps]}")

    # Print replica trees for inputs
    children = {v["id"]: [] for v in ssa_vals}
    for t, op, out_vid, in_vids, sym in ssa_ops:
        for iv in in_vids:
            children[iv].append((t, op, out_vid))

    print("Copies in trace:")
    for t, op, out_vid, in_vids, sym in ssa_ops:
        if op == "copy":
            sv = ssa_vals[in_vids[0]]
            ov = ssa_vals[out_vid]
            st = math.isqrt(sv["orig_addr"] - 1) + 1
            ot = math.isqrt(ov["orig_addr"] - 1) + 1
            uses = [(ct, cop) for ct, cop, _ in children[out_vid]]
            print(f"  t={t:3d}: copy {sym:8s} from vid={sv['id']:3d}(addr={sv['orig_addr']:2d},T{st},born={sv['birth']:2d},last={sv['last_read']:3d}) -> vid={out_vid:3d}(addr={ov['orig_addr']:2d},T{ot},last={ov['last_read']:3d},reads={ov['reads']}) uses={uses}")

    # Print muls order (i,j,k) and output reduction trees
    print("Muls order (t, i, j, k, A_src_kind, B_src_kind, orig_cost):")
    mul_list = []
    for t, op, out_vid, in_vids, sym in ssa_ops:
        if op == "mul":
            s1, s2 = ssa_vals[in_vids[0]], ssa_vals[in_vids[1]]
            # parse A[i,k] and B[k,j]
            if s1["sym"].startswith("A["):
                asym, bsym = s1["sym"], s2["sym"]
                av, bv = s1, s2
            else:
                asym, bsym = s2["sym"], s1["sym"]
                av, bv = s2, s1
            i, k = int(asym[2]), int(asym[4])
            k2, j = int(bsym[2]), int(bsym[4])
            assert k == k2
            c1 = math.isqrt(s1["orig_addr"] - 1) + 1
            c2 = math.isqrt(s2["orig_addr"] - 1) + 1
            mul_list.append((t, i, j, k, av["kind"], bv["kind"], c1 + c2))
    for m in mul_list:
        print(f"  t={m[0]:3d}: C[{m[1]},{m[2]}] += A[{m[1]},{m[3]}]({m[4]:5s}) * B[{m[3]},{m[2]}]({m[5]:5s})  cost={m[6]}")

    print("Outputs completion time and orig_addr:")
    for idx, ov in enumerate(out_vids):
        i, j = divmod(idx, 4)
        v = ssa_vals[ov]
        ot = math.isqrt(v["orig_addr"] - 1) + 1
        print(f"  O[{i},{j}]: born={v['birth']:3d}, orig_addr={v['orig_addr']:2d} (T{ot}), kind={v['kind']}")

if __name__ == "__main__":
    inspect("best_667", ROOT / "matmul/submissions/best_667.ir")
    print()
    inspect("best_675", ROOT / "matmul/submissions/best_675.ir")
