# Session Handoff & Campaign Summary (`SESSION_HANDOFF.md`)

**Updated At:** 2026-11-27T18:30+01:00  
**Git Branch:** `swarm/matmul-4x4-lean-bounds` (`main` untouched per repository rules)  
**Certified Interval:** **`[LB = 378, UB = 667]`** (`gap = 289`, `56.67%` of `[0, 667]` closed from below, snapshot `snap_0017_7bf91daf_19a9bb36`, Evaluator `v1.0.0`)  
**Live Dashboard:** `http://127.0.0.1:8765/` and static `swarm_4x4/index.html`

---

## 1. Certified Lower Bound Progression (`0 -> 187 -> 285 -> 302 -> 363 -> 366 -> 369 -> 378`)

Every lower-bound milestone is unconditionally proved in pure-kernel Lean 4 (`∀ p : Program, ValidMatmul4x4 p → p.cost ≥ bestLBScore`, checked by `Locked/CheckGate.lean` using ONLY `[propext, Classical.choice, Quot.sound]`):

1. **`snap_0003` (`LB = 187`, `lb_foundation`)**: Exact Abel tier summation (`TierDecomp.lean`) + mandatory input first-reads (`137`) + distinct exit reads (`50`).
2. **`snap_0004` (`LB = 285`, `lb_algebra`)**: $\mathbb{F}_2$ multilinear/exterior `(LinVec, QuadForm)` parity homomorphism (`Algebra.lean`), $I_8$ submatrix `omegaMask_not_imDimLe_7`, and $\mathbb{F}_{16}^\times$ Plotkin double-counting (`wedges_len_ge_30`).
3. **`snap_0006` (`LB = 302`, `lb_spacetime`)**: Multi-tier scratchpad span (`32 - S`), backward `lowPot` telescoping (`LowQ_0 >= 30`), and `H_3` creation hierarchy (`HighQ_0 >= 32`, `QNZ_1 >= 25`) (`SpaceTime.lean`).
4. **`snap_0010` (`LB = 363`, `lb_4use_amp`, `+61`)**: Untouched-Input 4-Read Amplification (`4 * N_4 + M_4 >= 112` -> `sum QZero >= 220`) + memory-aware `stepQLiveExact` (`QNZ_1 >= 31`) (`FourUse.lean`).
5. **`snap_0014` (`LB = 366`, `lb_loomis_whitney`, `+3` on `S=4`)**: Exterior Loomis-Whitney theorem (`dim(C ∩ Λ²(U)) <= floor(floor(d/4)^2 / 4)`) + `[7,9]` & `[5,11]` deduplicated output-finalization bounds (`3*N_4+M_4+4*QNZ_4 >= 95`, `3*N_4+M_4+3*QNZ_4 >= 93`) (`LoomisWhitney.lean`).
6. **`snap_0016` (`LB = 369`, `lb_integrator`, `+3` orthogonal on `S=0,1`)**: Integrated `CreationCluster.lean` (`d=4,6` Plotkin + `R_ext` chronological-pivot injection + `LowQ_0 + HighQ_0 >= 2 * recs.length >= 64` and `QNZ_1 >= 32`) with `LoomisWhitney.lean`.
7. **`snap_0017` (`LB = 378`, `lb_cutwidth_m1`, `+9`)**: Input-Arrival `m=1` (`u ∈ {1, 2}`) Cutwidth (`CutwidthM1.lean`) via 2-panel `20 - (a-2)(b-2) >= 16` + 4 forced neighbors + `LoomisWhitney.buildEchelon_props` (`R_{>4} >= 44, R_{>9} >= 34, R_{>16} >= 20`).

---

## 2. Certified Upper Bound & Exhaustive Optimality Evidence (`UB = 667`)

1. **Formal CP-SAT `INFEASIBLE` Certificate (`attempt_0011`)**: Across all $15^{16} \approx 6.57 \times 10^{18}$ associative binary reduction-tree shapes + exact `2t-1` per-tier coloring at `best_667` step slots, OR-Tools CP-SAT proved `cost <= 666` is formally **`INFEASIBLE`** in `1.561s` (`32,988` branches).
2. **All Non-Classical & Local Rank-Reduction Families Closed (`probe_nonclassical.py` + `attempt_0011`)**:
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
# 1. Verify full locked UB + Lean 4 pure-kernel LB (`[LB = 378, UB = 667]`):
/home/mnau/Projects/sutro-problems/swarm_4x4/.venv/bin/python /home/mnau/Projects/sutro-problems/swarm_4x4/.locked_eval/evaluator.py --mode full

# 2. Rebuild static HTML or launch live 3s-polling Auto-Research Dashboard:
/home/mnau/Projects/sutro-problems/swarm_4x4/.venv/bin/python /home/mnau/Projects/sutro-problems/swarm_4x4/dashboard.py --build
/home/mnau/Projects/sutro-problems/swarm_4x4/.venv/bin/python /home/mnau/Projects/sutro-problems/swarm_4x4/dashboard.py --serve --port 8765
```
