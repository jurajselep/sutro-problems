# Session Handoff & Campaign Summary (`SESSION_HANDOFF.md`)

The latest verified interval and full worker decisions are in [the snapshot ledger](SNAPSHOTS.jsonl) and [the attempt ledger](ATTEMPTS.log). The active research branch is `swarm/matmul-4x4-lean-bounds`.

## Relaunch on this workstation

Stopped on November 28, 2026. The strongest completed check was **452 ≤ optimum ≤ 664** (gap 212). The dashboard ledger was at **450–664** when the services stopped. Attempt 666's separate clean evaluation finished in 89.14 seconds and its promotion was still queued. [Clean evaluator result](attempts/attempt_0666_lb_component_452_close_two_surviving_families_with_physical_leaf_counts/work/clean-check.json)

### Start the dashboard only

Run as `mnau` on this workstation. This starts the two dashboard listeners and restores their automatic startup at login or boot.

```bash
cd ~/Projects/sutro-problems
tail_ip=$(tailscale ip -4)
systemctl --user enable --now sutro-4x4-dashboard@127.0.0.1.service "sutro-4x4-dashboard@${tail_ip}.service"
printf 'Dashboard: http://%s:8765/\n' "$tail_ip"
curl -fsS "http://${tail_ip}:8765/api/progress"
```

The saved Tailscale IP is **100.98.172.40**. Use the printed address from a device on the tailnet, or open the dashboard locally. [Tailnet dashboard](http://100.98.172.40:8765/) · [Local dashboard](http://127.0.0.1:8765/)

### Resume the research campaign

To restore the previous eight-worker campaign and its rolling 24-hour windows, run the following from the same checkout. The supervisor recovers the interrupted team wave from disk. The renewal timer opens the next window if the bounds still differ.

```bash
cd ~/Projects/sutro-problems
systemctl --user enable "$PWD/swarm_4x4/sutro-4x4-campaign.service" "$PWD/swarm_4x4/sutro-4x4-renew.timer"
systemctl --user start sutro-4x4-renew.timer sutro-4x4-renew.service
systemctl --user status --no-pager sutro-4x4-campaign.service sutro-4x4-renew.timer
```

Seven separately launched evaluations were also interrupted. To replay the saved candidates after relaunch, run this from the repo root. It checks attempt 666 first and skips any decision already in the ledger.

```bash
for id in 0666 0663 0664 0665 0667 0668 0669; do
  if ! grep -Fq " | attempt=$id |" swarm_4x4/ATTEMPTS.log; then
    python3 swarm_4x4/harness.py evaluate swarm_4x4/attempts/attempt_"${id}"_* || break
  fi
done
```

## Continuous run, November 27–28

The service launched at 22:06:55 UTC with a 24-hour search budget and eight roles. The first wave raised the lower bound to 436 and lowered the upper bound to 665. Read the dashboard or the last snapshot-ledger entry for later improvements. [Campaign status](http://100.98.172.40:8765/api/progress) · [First combined certificate](snapshots/snap_0056_adeae94f_a2c20a9e)

## Rust experiments and the 666 program

The pilot finished with **433 ≤ optimum ≤ 666**, a gap of 233 read-cost units. The shared evaluator accepted snapshot `snap_0051_ee3356cc_94a34d28` at commit `49ca4f0`. The first improvement to 431 used the nine-cell operand cover. Its combination with the four-cell operand-mixing proof gave 432. Counting when a copied input first participates in addition or subtraction raised the floor to 433. The Rust projection retains 29 aggregate cases at that cost. [Frozen proof](snapshots/snap_0051_ee3356cc_94a34d28/lean/Matmul4x4/LowerBound.lean)

A resident Rust worker replies to each count query as it arrives. The 640-query adaptive benchmark measured 45.6 µs median, 273.6 µs p95, and 15.1 ms median with a new cached process for every query. The 128-query batch including copy charges at costs 429–436 took 29.5 ms end to end. The independent scanner matched the optimized counts in 732 cross-checks. [Adaptive latency](scripts/extremal_worker_benchmark.json) · [Batch throughput](scripts/extremal_joint_benchmark.json)

Attempt 48 reached 666 by changing product order, addition order and copy placement on the independent 667 trace. Attempt 52 then certified optimality of 666 for that fixed arithmetic trace with a single live copy of each semantic value. The subsequent 91,358,696 native proposals tied it. The next UB search can reorder the arithmetic or use overlapping copies. [Witness](snapshots/snap_0048_ee3356cc_4a5b4db6/best_4x4.ir) · [Restricted certificate](attempts/attempt_0052_ub_joint_migration_all_values/REPORT.md)

## Research after snapshot 17

The preceding wave established 430 ≤ optimum ≤ 667, with a gap of 237 read-cost units. Snapshot `snap_0042_7bf91daf_4a5b4db6`, commit `ba9cf1b`, contains the proof and exact program.

| Accepted lower bound | What the proof adds |
| ---: | --- |
| 379 | Couples the reads before and after selected output-finalization cuts. |
| 385 | Charges the extra essential products forced by an untouched input direction. |
| 388 | Shows that exactly 30 essential products require 60 distinct operand directions. |
| 400 | Counts operand directions across fifteen full-rank output combinations. |
| 403 | Tightens that count for repeatedly used, untouched input directions. |
| 423 | Counts how each required direction reaches the four cheapest cells, charging linear-form creation, copies and expensive operand reads. |
| 425 | Charges one low-rank quadratic read for every essential product, in addition to 32 high-rank reads. |
| 428 | Counts the products that actually contribute a quadratic result, coupling their number to the reads above address one. |
| 429 | Combines that exact product count with the extra read needed to bring operand directions into the cheapest cells. |
| 430 | Once final outputs occupy the four cheapest cells, the program must pay an additional quadratic read or a more expensive exit read. |

The 425 proof excludes the former 423-point assignment at 41 essential products. The upper-bound lane verified a second 667 program and brought an independently constructed outer-product program from 678 to 670. Twelve proposals received score decisions in this wave. Two more worker launches were reissued after a shell setup failure.

The eight-role wave started from 425. Its outer-product scheduling role improved the separately constructed 670 witness to 667. The result uses 222 read-cost units on multiplications, 267 on additions, 126 on copies and 52 on exit. [Independent program](attempts/attempt_0040_ub_outer_schedule_early_output/work/best_early_outer.ir)

The eight research roles and two subsequent integrations finished. The locked evaluator accepted 428, 429 and 430. The Rust scan returns seven projected rows at 430. A provisional field-extension constraint eliminates all seven; formalizing its program-level implication is the next proof question.

The [ranked open questions](BETS.md) and [worker instructions](BRIEF.md) are available to subsequent workers. The compact API reports zero active lanes once a bounded wave has completed. All scores and commits in this wave are local.


---

## 1. Historical lower-bound progression through snapshot 17 (`0 -> 187 -> 285 -> 302 -> 363 -> 366 -> 369 -> 378`)

Every lower-bound milestone is unconditionally proved in pure-kernel Lean 4 (`∀ p : Program, ValidMatmul4x4 p → p.cost ≥ bestLBScore`, checked by `Locked/CheckGate.lean` using ONLY `[propext, Classical.choice, Quot.sound]`):

1. **`snap_0003` (`LB = 187`, `lb_foundation`)**: Exact Abel tier summation (`TierDecomp.lean`) + mandatory input first-reads (`137`) + distinct exit reads (`50`).
2. **`snap_0004` (`LB = 285`, `lb_algebra`)**: $\mathbb{F}_2$ multilinear/exterior `(LinVec, QuadForm)` parity homomorphism (`Algebra.lean`), $I_8$ submatrix `omegaMask_not_imDimLe_7`, and $\mathbb{F}_{16}^\times$ Plotkin double-counting (`wedges_len_ge_30`).
3. **`snap_0006` (`LB = 302`, `lb_spacetime`)**: Multi-tier scratchpad span (`32 - S`), backward `lowPot` telescoping (`LowQ_0 >= 30`), and `H_3` creation hierarchy (`HighQ_0 >= 32`, `QNZ_1 >= 25`) (`SpaceTime.lean`).
4. **`snap_0010` (`LB = 363`, `lb_4use_amp`, `+61`)**: Untouched-Input 4-Read Amplification (`4 * N_4 + M_4 >= 112` -> `sum QZero >= 220`) + memory-aware `stepQLiveExact` (`QNZ_1 >= 31`) (`FourUse.lean`).
5. **`snap_0014` (`LB = 366`, `lb_loomis_whitney`, `+3` on `S=4`)**: Exterior Loomis-Whitney theorem (`dim(C ∩ Λ²(U)) <= floor(floor(d/4)^2 / 4)`) + `[7,9]` & `[5,11]` deduplicated output-finalization bounds (`3*N_4+M_4+4*QNZ_4 >= 95`, `3*N_4+M_4+3*QNZ_4 >= 93`) (`LoomisWhitney.lean`).
6. **`snap_0016` (`LB = 369`, `lb_integrator`, `+3` orthogonal on `S=0,1`)**: Integrated `CreationCluster.lean` (`d=4,6` Plotkin + `R_ext` chronological-pivot injection + `LowQ_0 + HighQ_0 >= 2 * recs.length >= 64` and `QNZ_1 >= 32`) with `LoomisWhitney.lean`.
7. **`snap_0017` (`LB = 378`, `lb_cutwidth_m1`, `+9`)**: Input-Arrival `m=1` (`u ∈ {1, 2}`) Cutwidth (`CutwidthM1.lean`) via 2-panel `20 - (a-2)(b-2) >= 16` + 4 forced neighbors + `LoomisWhitney.buildEchelon_props` (`R_{>4} >= 44, R_{>9} >= 34, R_{>16} >= 20`).

---

## 2. Certified upper bound and restricted schedule searches (`UB = 667`)

1. **Formal CP-SAT `INFEASIBLE` Certificate (`attempt_0011`)**: Across all $15^{16} \approx 6.57 \times 10^{18}$ associative binary reduction-tree shapes + exact `2t-1` per-tier coloring at `best_667` step slots, OR-Tools CP-SAT proved `cost <= 666` is formally **`INFEASIBLE`** in `1.561s` (`32,988` branches).
2. **Tested nonclassical and local rank-reduction schedules (`probe_nonclassical.py` + `attempt_0011`)**:
   - Local 1-block `63`-mul Winograd–Strassen (`672` schedules): best = **`744`** (zero-copy chordal floor `858`).
   - Shared-A / Shared-B 2-block `62`-mul (`960` schedules): best = **`781`**.
   - Local Winograd-1968 quadratic (`13` schedules): best = **`800`**.
   - 4-block `60`-mul (`887`), global `48`-mul Winograd (`1,226`), global `56`-mul 1-level Strassen (`1,244`), `49`-mul 2-level Strassen (`1,547`).
3. **Massive Classical Neighborhood & De-Novo Basin Searches (`>4.57B` Verified Evaluations)**:
   - `attempt_0007` (`4.26B` C++20 physical-IR SA) + `attempt_0009` (`294.1M` dynamic-copy `K in [14..26]` SA + `5,113` MILP panels) + `attempt_0011` (`>3.1M` 8-worker wide-band `band=32` & 65-op half-program CP-SAT branches) -> **`667`**.
   - `attempt_0015` (zero-seed de-novo 6-replica C++20 Parallel Tempering + MILP/CP-SAT across 24 contraction-distinct basins): discovered a brand-new **`678`** `outer_k` basin from scratch (`mul=239`, `exit=54`, 6 `(2+2)` balanced trees, beating `hkkk_ilp` `683` by `-5` without seeing `best_667`) while confirming `667` remains undefeated.

---

## 3. Reproducibility & Live Web Dashboard

```bash
# 1. Verify full locked UB + Lean 4 pure-kernel LB for the current snapshot:
/home/mnau/Projects/sutro-problems/swarm_4x4/.venv/bin/python /home/mnau/Projects/sutro-problems/swarm_4x4/.locked_eval/evaluator.py --mode full

# 2. Rebuild static HTML or launch live 3s-polling Auto-Research Dashboard:
/home/mnau/Projects/sutro-problems/swarm_4x4/.venv/bin/python /home/mnau/Projects/sutro-problems/swarm_4x4/dashboard.py --build
/home/mnau/Projects/sutro-problems/swarm_4x4/.venv/bin/python /home/mnau/Projects/sutro-problems/swarm_4x4/dashboard.py --serve --port 8765
```
