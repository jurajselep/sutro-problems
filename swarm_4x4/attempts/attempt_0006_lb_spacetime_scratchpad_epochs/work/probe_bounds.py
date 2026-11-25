#!/usr/bin/env python3
"""Probe exact tier read counts and candidate mathematical lower bounds on best_667.ir (and all repo 4x4 IRs)."""
import glob
import math
import os
import sys

REPO_ROOT = "/home/mnau/Projects/sutro-problems"
sys.path.insert(0, REPO_ROOT)
import matmul


def parse_ir(ir_text):
    lines = [ln.strip() for ln in ir_text.replace(";", "\n").splitlines() if ln.strip()]
    inputs = [int(x) for x in lines[0].split(",")]
    outputs = [int(x) for x in lines[-1].split(",")]
    ops = []
    for ln in lines[1:-1]:
        op, _, rest = ln.partition(" ")
        args = [int(x) for x in rest.split(",")]
        if op == "copy":
            dst, src = args
            ops.append((op, dst, [src]))
        else:
            if len(args) == 3:
                dst, s1, s2 = args
            else:
                dst, s2 = args
                s1 = dst
            ops.append((op, dst, [s1, s2]))
    return inputs, ops, outputs


def analyze_ir(name, ir_text):
    score = matmul.score_4x4(ir_text)
    inputs, ops, outputs = parse_ir(ir_text)
    tiers = [0, 1, 4, 9, 16, 25, 36]
    ops_reads = [s for _, _, srcs in ops for s in srcs]
    exit_reads = list(outputs)
    all_reads = ops_reads + exit_reads

    print(f"=== {name} (score={score}, n_ops={len(ops)}, n_reads={len(all_reads)}) ===")
    sum_tiers = 0
    for S in tiers:
        ro = sum(1 for a in ops_reads if a > S)
        re = sum(1 for a in exit_reads if a > S)
        rt = ro + re
        sum_tiers += rt
        print(f"  S={S:2d}: R_>{S:2d} = {rt:3d}  (ops={ro:3d}, exit={re:2d})")
    max_a = max(all_reads + inputs)
    print(f"  Sum over S in {tiers}: {sum_tiers} (actual score={score}, max_addr={max_a})")

    # Check epoch structures for each S in {1, 4, 9, 16, 25}:
    # Suppose we cut execution into k epochs where each epoch has <= B reads from > S.
    for S in [1, 4, 9, 16, 25]:
        # Count distinct input addresses > S read, vs repeated reads > S, vs non-input reads > S
        mem_origin = {a: ("in", idx) for idx, a in enumerate(inputs)}
        in_first = set()
        in_re = 0
        non_in = 0
        writes_above_S_read_later = 0
        for step, (op, dst, srcs) in enumerate(ops):
            for s in srcs:
                if s > S:
                    orig = mem_origin.get(s, ("?", -1))
                    if orig[0] == "in":
                        if orig[1] not in in_first:
                            in_first.add(orig[1])
                        else:
                            in_re += 1
                    else:
                        non_in += 1
            mem_origin[dst] = ("op", step)
        print(
            f"  [S={S:2d} breakdown] ops_reads>{S}={sum(1 for a in ops_reads if a > S)}: "
            f"first_in_reads={len(in_first)} (min 32-S={max(0,32-S)}), "
            f"repeat_in_reads={in_re}, computed_val_reads={non_in}"
        )


if __name__ == "__main__":
    cand_path = "/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0006_lb_spacetime_scratchpad_epochs/candidate/best_4x4.ir"
    analyze_ir("best_667.ir", open(cand_path).read())
    for p in sorted(glob.glob(f"{REPO_ROOT}/matmul/submissions/*.ir")):
        txt = open(p).read()
        try:
            matmul.score_4x4(txt)
        except Exception:
            continue
        analyze_ir(os.path.basename(p), txt)
