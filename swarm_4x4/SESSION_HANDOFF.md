# Session Handoff & Resume State (`SESSION_HANDOFF.md`)

**Saved At:** 2026-11-25T18:10+01:00  
**Conversation ID:** `6bb08270-b844-4dec-94b0-841c64092aaa`  
**Git Branch:** `swarm/matmul-4x4-lean-bounds` (`main` untouched per repo rules)  
**Certified Interval:** **`[LB = 302, UB = 667]`** (`gap = 365`, snapshot `snap_0006_7bf91daf_72a5f091`, Evaluator `v1.0.0`)

---

## 1. Certified Progress & Snapshots in `BEST/`

1. **Locked Infrastructure (`swarm_4x4/.locked_eval/` & `lean_proj/Matmul4x4/Locked/`)**:
   - `Spec.lean` (`chmod 444`): Exact 1-to-1 formalization of `matmul/matmul.py` (`score_4x4`, `ceilSqrtAux`, `Poly`, `polyMulChecked` degree `<= 2`, `Program.cost`, `ValidMatmul4x4`).
   - `CheckGate.lean` (`chmod 444`): Kernel axiom inspector enforcing `{propext, Classical.choice, Quot.sound}` only (blocks `sorry`, custom `axiom`, and `native_decide` / `Lean.ofReduceBool`).
   - `evaluator.py` (`chmod 555`) + `golden_hashes.json` (`chmod 444`): SHA-256 tamper check + `matmul.score_4x4` + 20x2 poisoned-memory numeric matrix fuzzer + isolated sandbox `lake build Matmul4x4`.
   - Verify anytime with:
     ```bash
     /home/mnau/Projects/sutro-problems/swarm_4x4/.venv/bin/python /home/mnau/Projects/sutro-problems/swarm_4x4/.locked_eval/evaluator.py --mode full
     ```

2. **Certified Lean 4 Unconditional Lower Bound Progression (`0 -> 187 -> 285 -> 302`)**:
   - `snap_0003` (`attempt_0003`, `lb_foundation`): **`LB = 187`** (`137` mandatory input first-reads + `50` exit reads).
   - `snap_0004` (`attempt_0004`, `lb_algebra`): **`LB = 285`** ($\mathbb{F}_2$ multilinear/exterior homomorphism, $I_8$ submatrix `quadAdded >= 25`, $\mathbb{F}_{16}^\times \times \mathbb{F}_{16}^\times$ rank compression `7200 <= sumStepsWeight`).
   - `snap_0006` (`attempt_0006`, `lb_spacetime`, current `BEST/lean/`): **`LB = 302`** (`50` exit + `60 QZero(0)` + `30 LowQ(0)` + `32 HighQ(0)` + `31 QZero(1)` + `25 QNZ(1)` + `74` from `QZero(4,9,16,25) >= 28,23,16,7` via `F_{16}` Plotkin `wedges >= 30`, backward `lowPot` telescoping, and chronological `H_3` creation hierarchy).

3. **Completed Upper Bound Explorations (`UB = 667` across `>4.55B` Verified Evaluations)**:
   - `probe_nonclassical.py`: Global 48-mul Winograd (`1,226`) and global 56-mul 1-level Strassen (`1,244`) ruled out globally.
   - `attempt_0002` (`ub_global_sa`): `22.2M` SSA SA evals + 32-pool exact 8-tier MILP -> `667`.
   - `attempt_0005` (`ub_cpsat`): Banded CP-SAT (`band=10`) + 16 `(2+2)` tree swaps + 55 replica LNS iters -> `667`.
   - `attempt_0007` (`ub_phys_sa`): **`4.26B`** C++20 bitmask physical-IR SA evals (`23.02M/s`) + 50-pool MILP & CP-SAT -> `667` (discovered zero-Tier-7-spill `max_addr = 36` schedules in `attempt_0007.../work/pool_cand_01_667.ir`, `08`, `09` that trade `+1` elsewhere and still score `667`).
   - `attempt_0009` (`ub_relay_sa`): `5,113` multi-opening (`t=0`) & 2-hop `B`-compaction schedules under exact `2t-1` LP/MILP + single-thread Unison CP-SAT + **`294.1M`** dynamic-copy (`K in [14..26]`, `556k` accepted splits, `684k` accepted coalesces) C++20 physical-IR SA evals (`attempt_0009.../work/relay_sa.cpp`) + Stage-4 MILP/CP-SAT -> `667`.

---

## 2. Prepared Wave 3 Workspaces & Immediate Next Steps Upon Resume

*(Note: Once restarted with `--dangerously-skip-permissions`, subagents can also invoke `run_command` directly without hitting 60s UI permission timeouts!)*

### A. Wave 3 Lower Bound: `attempt_0010_lb_4use_amp_untouched_input_4read_lb363` (`LB: 302 -> 363`)
Workspace already prepared with certified `302` Lean files in `candidate/lean/Matmul4x4/`.
Keep `Pigeonhole.lean`, `TierDecomp.lean`, `Algebra.lean`, `SpaceTime.lean` untouched; add `Matmul4x4/Proofs/FourUse.lean` + set `bestLBScore := 363` in `LowerBound.lean`:
1. **Part A (`+55` points: `QZero` multi-tier sum `165 -> 220`) — Untouched-Input 4-Read Amplification**:
   - Split `traceCount isQZero S = traceNonMulQZero S + traceMulQZero S` (`N_S + M_S`).
   - Prove `M_0 >= 60` (`2 * essMuls`), `M_1 >= 30` (`essMuls`, since `qOfPoly prod != qZero -> s1 != s2 -> s1 > 1 \/ s2 > 1`), and monotonicity `N_0 >= N_4`, `N_1 >= N_4`.
   - For each `u : Fin 32` (`a_u := nthDef 0 p.inputs u.val`), if `traceNonMulHits a_u initMem p.ops = 0`, inductive invariant `invU` (`memGet mem b = some v -> lOfPoly v u = true -> b = a_u /\ isQZero v`) holds across all 4 opcodes (`copy`/`add`/`sub` have `0` hits on `a_u`, and `mul` writes `lOfPoly prod = vZero`).
   - Any wedge `(w1, w2)` with `(w1 u || w2 u) = false` has `iota (wedge w1 w2) u = vZero`; the 4 outputs involving `u` (`cOut (u/4) 0..3` or `cOut 0..3 ((u-16)%4)`) have 4 pivot-orthogonal unit contractions at `u`, so `>= 4` wedges in `collectEssMulWedges` satisfy `(w1 u || w2 u) = true`, forcing `traceMulHits a_u initMem p.ops >= 4`.
   - Summing `4 <= 4 * nonMulHits(a_u) + mulHits(a_u)` over the `>= 28` distinct input addresses `a_u > 4` (`NoDup p.inputs`) gives **`4 * N_4 + M_4 >= 112`**, hence `4 * (N_0 + N_1 + N_4 + M_4) >= 3 * (4 * N_4 + M_4) >= 336 -> N_0 + N_1 + N_4 + M_4 >= 84`.
   - Total `QZero` across `S in {0,1,4,9,16,25}` `>= (60 + 30) + 84 + 23 + 16 + 7 = 220` (`+55` -> `LB = 357`).
2. **Part B (`+6` points: `traceCount isQNonZero 1` `25 -> 31`) — Memory-Aware `qLiveExact`**:
   - Refine `stepQLive` to `stepQLiveExact mem'` returning `rem` whenever `qOfPoly vd = qZero`.
   - Then `copy` and `qZero`-producing or single-`QZero`-parent `add`/`sub` steps satisfy `L_before <= L_after` with `0` `QNZ(1)` cost; every step decreasing `lowPot` has `s1 != s2` and both parents `isQNonZero` (`QNZ(1) >= 1`), giving `30 + 32 <= 2 * traceCount isQNonZero 1 -> traceCount isQNonZero 1 >= 31` (`+6` -> **`LB = 363`**).

### B. Wave 3 Upper Bound: `attempt_0011_ub_hybrid_cpsat_local_63mul_strassen_deep_cpsat` (`UB < 667` or Half-Program Infeasibility Certificates)
Workspace already prepared at `swarm_4x4/attempts/attempt_0011_ub_hybrid_cpsat_local_63mul_strassen_deep_cpsat`:
1. Test local late-row (`Rows 2..3`) **1-block `63`-mul** and **shared-A 2-block `62`-mul Winograd–Strassen** + **local Waksman** hybrids under `solve_tier_exact` (from `attempt_0009/work/exact_alloc.py`).
2. Run **8-worker OR-Tools CP-SAT `AddCumulative`** (`2` parallel jobs × `8` workers = `16` cores) warm-started at `667` with strict **`obj <= 666`** cutoff on:
   - Wide-band (`band = 32`) across top 8 diverse `667` elites (`best_667`, `transpose`, `max_addr=36` `pool_cand_01`, `K=19..22` `sa_pool` elites), and
   - Unrestricted **65-op half-program LNS windows** (recording any formal `INFEASIBLE` optimality certificates if `< 667` is proved impossible on 65-op regions).
