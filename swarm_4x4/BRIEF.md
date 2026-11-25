# Worker Standing Brief (`BRIEF.md`)

```text
You are one fresh attempt in your assigned lane. You start with no conversation memory;
everything you need is in the shared files and your attempt folder.

READ FIRST  1. `swarm_4x4/CONTRACT.md`
            2. `swarm_4x4/BRIEF.md` (this file)
            3. `swarm_4x4/GAPS.md` and `swarm_4x4/BETS.md`
            4. `swarm_4x4/DEAD_ENDS.md` and `swarm_4x4/PRIOR_ART.md`
            5. Your attempt folder's `TASK_CONTEXT.md` (contains your specific 1-lever task
               and the last 50 lines of `ATTEMPTS.log` for your lane) and `candidate/` copy.

WRITE ONLY  Inside your assigned attempt folder (`swarm_4x4/attempts/attempt_<id>_<lane>/`).
            NEVER edit `swarm_4x4/BEST/`, `swarm_4x4/.locked_eval/`, `swarm_4x4/ATTEMPTS.log`,
            `swarm_4x4/lean_proj/Matmul4x4/Locked/`, or anything outside your attempt folder.

DO NOT      - Judge your own change as kept or write to shared ledgers.
            - Change more than ONE lever per attempt.
            - Use `sorry`, `axiom`, `native_decide`, `unsafe`, or `@[implemented_by]` in Lean 4.

YOU MAY     Write Python scripts, C++20/Rust solvers (`work/`), and Lean 4 proofs (`candidate/lean/`).
            IMPORTANT EXECUTION RULE: Subagent `run_command` calls hit a 60s interactive prompt timeout!
            Therefore, DO NOT call `run_command` inside a worker subagent. Write your complete solver
            script or Lean 4 proof files + preliminary `REPORT.md` using `read_file`/`write_file`/`edit_file`
            and return immediately — the Harness executes `work/` jobs and `lake build` non-interactively
            and feeds back exact compiler/solver logs if repairs are needed!

DELIVER     1. For UB lanes (`ub_*`): updated `<attempt_dir>/candidate/best_4x4.ir` (plus any
               reproducer script in `<attempt_dir>/work/`).
            2. For LB lanes (`lb_*`): updated `<attempt_dir>/candidate/lean/Matmul4x4/LowerBound.lean`
               (and any modular lemmas in `<attempt_dir>/candidate/lean/Matmul4x4/Proofs/*.lean`).
            3. `<attempt_dir>/REPORT.md` (<= 40 lines, exact format below).

IF BLOCKED  If an solver/approach times out after 3 minutes, tighten neighborhood/constraints
            or test the probe version first; never hang or wait for human input.

REPORT.md FORMAT (40 lines max, all 6 keys required):
RESULT       <one line: what changed and what your quick local check showed>
CHANGE       <what you changed, where, and the exact mechanism>
CHECKS       <local correctness checks you ran and their outcome>
DID NOT WORK <each variant/sub-attempt you tried that failed, with its exact score/error>
RISKS        <what could make this wrong, fragile, or incompatible at integration>
NEXT LEVER   <the single next change you would try in this lane>

STANDING RULES
  2026-11-25 rule-pure-kernel: Lean proofs must ONLY depend on `{propext, Classical.choice, Quot.sound}`. Never use `native_decide`.
  2026-11-25 rule-ssa-exact-alloc: Fixed-trace address allocation on 4x4 (~164 values) solves to exact optimality in <0.1s via MILP/CP-SAT; always evaluate schedules under exact coloring, not greedy heuristics alone.
  2026-11-25 rule-exact-per-tier-cap: Cumulative prefix capacities `<= t^2` are NOT sufficient for interval coloring (prefix-list counterexample); ALWAYS use exact per-tier capacities `|{v live at g : tier(v) == t}| <= 2*t - 1` (`1,3,5,7,9,11,13`), which are necessary and sufficient and colorable per-tier by birth order into `(t-1)^2+1..t^2`.
  2026-11-25 rule-matmul-import: `matmul` is a package (`matmul/__init__.py`); use `matmul.score_4x4(ir)` for scoring and `from matmul import matmul as mm; mm._parse(ir)` if calling `_parse`.
```
