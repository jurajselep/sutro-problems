# Optimization Contract (`CONTRACT.md`)

**Date:** 2026-11-25  
**Owner:** Human / Campaign Coordinator

```text
GOAL        1) Upper Bound (UB): Find a valid 4x4 matmul v0 IR with score_4x4(ir) < 667
               (strictly beating the 667 leaderboard record), certified in both Python
               `matmul.score_4x4` and Lean 4 `UpperBound.matmul_4x4_upper_bound`.
            2) Lower Bound (LB): Prove the largest possible unconditional lower bound
               `∀ p : Program, ValidMatmul4x4 p → p.cost ≥ LB` in Lean 4 with pure kernel
               axioms only.
            The ongoing campaign improves both bounds until they agree. Compare lower proofs
            at equal strength by transitive source lines, compressed bytes and clean verification
            time. Seek structural arguments that cover many cases in one theorem. Measure
            distinct candidate screens and complete independent checks per wall second on both sides. The original upper-bound target is its first construction milestone.
            Check the certified interval from the current immutable snapshot:
              tail -n 1 swarm_4x4/SNAPSHOTS.jsonl | python3 -c 'import json,sys; s=json.load(sys.stdin); l,u=s["lb_score"],s["ub_score"]; print("CLOSED" if l==u else "OPEN", l, u)'
            Reproduce the current artifacts from source:
              swarm_4x4/.venv/bin/python swarm_4x4/.locked_eval/evaluator.py --mode full

SCORE       Two exact integer metrics tracked jointly, closing the interval [LB, UB]:
            - UB = matmul.score_4x4(ir)  (integer read-cost; LOWER is better; baseline = 667).
              Sensitivity: -1 read-cost unit = +1 point toward closing [LB, UB].
              Every address `a >= 1` pays `ceil(sqrt(a))` per read; writes & input placement
              cost 0; exit reads pay `ceil(sqrt(out_k))` for each of the 16 outputs.
            - LB = Matmul4x4.LowerBound.bestLBScore (integer theorem bound; HIGHER is better;
              baseline = 0). Must satisfy `LB <= UB`.

CORRECT     UB gates:
              1. `matmul.score_4x4(ir)` passes exact symbolic Z[x_0..x_31] degree-<=2 check.
              2. Independent symbolic + 20x2 poisoned-buffer numeric matrix fuzzer passes.
              3. 32 distinct positive input addrs; 16 distinct written positive output addrs.
              4. Lean 4 kernel theorem `ValidMatmul4x4 bestProgram` compiles without sorry.
            LB gates:
              1. `Matmul4x4/Locked/Spec.lean` & `CheckGate.lean` match golden SHA-256 hashes.
              2. `lake build` compiles `LowerBound.matmul_4x4_lower_bound` with exact signature
                 `∀ p : Program, ValidMatmul4x4 p → p.cost ≥ bestLBScore`.
              3. `Lean.collectAxioms` contains ONLY subset of `{propext, Classical.choice, Quot.sound}`
                 (NO `sorryAx`, NO custom `axiom`, NO `Lean.ofReduceBool` / `native_decide`,
                 NO `@[implemented_by]` / `@[extern]` / `unsafe`).

RULES       2026-11-25: Workers ONLY edit inside their assigned attempt folder.
            2026-11-25: Never edit `BEST/`, `.locked_eval/`, `ATTEMPTS.log`, `Spec.lean`,
                        `CheckGate.lean`, or `matmul/matmul.py`.
            2026-11-25: Spirit of the rules: UB must genuinely compute 4x4 matrix multiplication
                        under v0 (`add`, `sub`, `mul`, `copy`, degree <= 2); LB must prove a
                        genuine mathematical theorem on unmodified `Spec.ValidMatmul4x4`.

SIGNAL      evaluator v1.0.0 (`swarm_4x4/.locked_eval/evaluator.py`), deterministic exact static
            model, A/A noise band +-0 (0.000%), calibrated 100% bit-exact to `matmul.score_4x4`
            on 2026-11-25 across all 10 historical 4x4 artifacts.

HOLDOUT     Canonical upstream `python3 -S matmul/test_matmul.py` + standalone `CheckGate.lean`
            audit; run on integrated snapshots only.

BUDGET      Local workstation (24-thread i9-12900K, 62 GiB RAM, RTX 3080); per-attempt wall cap:
            10 minutes max for search/compilation; evaluator timeout: 120s.

PERMISSIONS Real-scorer / snapshot promotion: `harness.py` only.
            Evaluator changes: Supervisor only, with version bump and full re-calibration.

STOP        Owner update, 2026-11-27: run successive 24-hour windows until the independently
            certified lower and upper bounds agree. At each window boundary the supervisor
            finishes submitted checks, then opens the next window while the gap is positive.
            Switch research methods after unsuccessful attempts and retain their reports.
```
