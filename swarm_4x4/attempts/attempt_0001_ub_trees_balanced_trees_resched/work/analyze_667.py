import sys
import time
import math
from pathlib import Path

sys.path.insert(0, "/home/mnau/Projects/sutro-problems")
import matmul
from matmul import matmul as mm

IR_667 = Path("/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0001_ub_trees_balanced_trees_resched/candidate/best_4x4.ir").read_text()
IR_675 = Path("/home/mnau/Projects/sutro-problems/matmul/submissions/best_675.ir").read_text()

def cell_cost(a: int) -> int:
    return math.isqrt(a - 1) + 1

def decompile_to_ssa(ir: str):
    inp_addrs, raw_ops, out_addrs = mm._parse(ir)
    # Map current address -> SSA value name and polynomial
    mem_ssa = {}
    mem_poly = {}
    ssa_info = {} # name -> dict(kind, poly, birth, addr)
    for idx, a in enumerate(inp_addrs):
        if idx < 16:
            name = f"A_{idx//4}_{idx%4}"
        else:
            bidx = idx - 16
            name = f"B_{bidx//4}_{bidx%4}"
        poly = {(idx,): 1}
        mem_ssa[a] = name
        mem_poly[a] = poly
        ssa_info[name] = {"kind": "input", "poly": poly, "birth": -1, "orig_addr": a}

    ssa_ops = []
    copy_cnt = 0
    mul_cnt = 0
    add_cnt = 0
    for t, (opc, oprs) in enumerate(raw_ops):
        if opc == "copy":
            dest, src = oprs
            src_name = mem_ssa[src]
            poly = mem_poly[src]
            copy_cnt += 1
            out_name = f"c{copy_cnt}_{src_name}"
            ssa_ops.append((opc, out_name, [src_name], dest, [src]))
            mem_ssa[dest] = out_name
            mem_poly[dest] = poly
            ssa_info[out_name] = {"kind": "copy", "poly": poly, "birth": t, "orig_addr": dest, "src": src_name}
        else:
            if len(oprs) == 3:
                dest, s1, s2 = oprs
            else:
                dest, s2 = oprs
                s1 = dest
            n1, n2 = mem_ssa[s1], mem_ssa[s2]
            p1, p2 = mem_poly[s1], mem_poly[s2]
            poly = mm._POLYNOMIAL_BINARY[opc](p1, p2)
            if opc == "mul":
                mul_cnt += 1
                # Identify A_i_k * B_k_j
                mon = list(poly.keys())[0]
                u, v = mon
                i, k1 = u // 4, u % 4
                k2, j = (v - 16) // 4, (v - 16) % 4
                assert k1 == k2, f"weird mul {mon}"
                out_name = f"p_{i}_{j}_{k1}"
            else:
                add_cnt += 1
                out_name = f"s{add_cnt}"
            ssa_ops.append((opc, out_name, [n1, n2], dest, [s1, s2]))
            mem_ssa[dest] = out_name
            mem_poly[dest] = poly
            ssa_info[out_name] = {"kind": opc, "poly": poly, "birth": t, "orig_addr": dest, "ins": [n1, n2]}

    out_names = []
    for idx, a in enumerate(out_addrs):
        i, j = idx // 4, idx % 4
        oname = mem_ssa[a]
        out_names.append((i, j, oname, a))
    return inp_addrs, ssa_ops, out_names, ssa_info

inp_addrs, ssa_ops, out_names, ssa_info = decompile_to_ssa(IR_667)
print(f"Verified 667 score: {matmul.score_4x4(IR_667)}, ops={len(ssa_ops)}")

# Rename final output ssa names to O_i_j for clarity and inspect trees
rename_map = {}
for i, j, oname, a in out_names:
    rename_map[oname] = f"O_{i}_{j}"

clean_ops = []
for opc, out, ins, dest, raw_ins in ssa_ops:
    out2 = rename_map.get(out, out)
    ins2 = [rename_map.get(x, x) for x in ins]
    clean_ops.append((opc, out2, ins2, dest, raw_ins))

# Compute liveness and peak live count per gap
birth = {}
last_read = {}
nreads = {}
orig_addr = {}
for idx, a in enumerate(inp_addrs):
    name = f"A_{idx//4}_{idx%4}" if idx < 16 else f"B_{(idx-16)//4}_{(idx-16)%4}"
    birth[name] = -1
    nreads[name] = 0
    orig_addr[name] = a

for t, (opc, out, ins, dest, raw_ins) in enumerate(clean_ops):
    for v in ins:
        last_read[v] = t
        nreads[v] = nreads.get(v, 0) + 1
    birth[out] = t
    nreads[out] = 0
    orig_addr[out] = dest

T = len(clean_ops)
for i in range(4):
    for j in range(4):
        v = f"O_{i}_{j}"
        last_read[v] = T
        nreads[v] += 1

live_counts = []
for g in range(T + 1):
    lv = [v for v in birth if birth[v] < g <= last_read[v]]
    live_counts.append((g, len(lv), lv))

max_live = max(c for _, c, _ in live_counts)
print(f"Total SSA values: {len(birth)}, T={T}, max_live={max_live}")
print("Gaps with live >= 35:")
for g, c, lv in live_counts:
    if c >= 35:
        op_str = f"before op {g}: {clean_ops[g][:3]}" if g < T else "at exit"
        tier7 = [f"{v}@{orig_addr[v]}" for v in lv if orig_addr[v] > 36]
        outputs_live = [v for v in lv if v.startswith("O_")]
        sums_live = [v for v in lv if v.startswith("s")]
        prods_live = [v for v in lv if v.startswith("p_")]
        print(f"  gap {g:3d}: live={c:2d} ({op_str}) tier7={tier7} O={len(outputs_live)} s={len(sums_live)} p={len(prods_live)}")

print("\n--- Reduction trees in best_667 ---")
op_by_out = {out: (t, opc, ins, dest, raw_ins) for t, (opc, out, ins, dest, raw_ins) in enumerate(clean_ops)}

def describe_tree(v):
    if v.startswith("p_"):
        t, _, ins, dest, raw_ins = op_by_out[v]
        return f"{v}@{dest}(t={t},c={cell_cost(dest)})"
    t, opc, ins, dest, raw_ins = op_by_out[v]
    return f"({describe_tree(ins[0])} + {describe_tree(ins[1])})@{dest}[t={t},r={cell_cost(raw_ins[0])}+{cell_cost(raw_ins[1])}]"

for i in range(4):
    for j in range(4):
        v = f"O_{i}_{j}"
        t, _, _, dest, _ = op_by_out[v]
        print(f"O_{i}_{j} (exit@{dest}, cost={cell_cost(dest)}, done t={t}): {describe_tree(v)}")

print("\n--- Copies in best_667 ---")
for t, (opc, out, ins, dest, raw_ins) in enumerate(clean_ops):
    if opc == "copy":
        print(f"  t={t:3d}: copy {out}@{dest}(c={cell_cost(dest)}, reads={nreads[out]}, end={last_read[out]}) <- {ins[0]}@{raw_ins[0]}(c={cell_cost(raw_ins[0])}, end={last_read[ins[0]]})")
