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
            Run local probes and compile private Lean sources against the pinned project.
            Keep compiler products in work/ or a private temporary directory. For a clean
            build, copy the project scaffolding into work/, then overlay candidate/lean/.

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

### Running and observing a lane

`harness.py run-lane` starts a fresh Codex process for each attempt on this Linux workstation. Each process sees a read-only project and can write inside its assigned folder. The launcher uses the local Codex login, Bubblewrap and GNU timeout. The default is one ten-minute worker. Set a finite count for additional attempts. The evaluator runs after each proposal, and the next worker receives the latest accepted snapshot. A worker started by this command writes its report to `work/REPORT.md`. The launcher imports it after the worker exits.

```sh
python3 swarm_4x4/harness.py run-lane lb_arrival panel_cut --minutes 8 --attempts 1 \
  --task 'Test a disjoint arrival cut above address nine, report the relaxation optimum, and prove any gain.'
```

The frontend and read-only JSON endpoints are served on the machine's Tailscale address. `GET /api/progress` gives the certified interval, snapshot ID, team updates and ranked blockers. `GET /api/state` includes the detailed ledgers and IR trace. The frontend refreshes every three seconds. Worker notes describe research in progress. Only the harness ledger changes the certified interval. The enabled user services `sutro-4x4-dashboard@100.98.172.40.service` and `sutro-4x4-dashboard@127.0.0.1.service` serve the tailnet and loopback addresses. A static copy can be refreshed with `python3 swarm_4x4/dashboard.py --build`.

The upstream holdout suite imports pytest. Run `uv run --no-project --with pytest python -m pytest -q matmul/test_matmul.py` from the repository root.

### Running the eight-role team

Run `python3 swarm_4x4/harness.py run-team --workers 8 --minutes 10` for one bounded wave. The current roster assigns five roles to the lower bound and three to the search for a cheaper program. The assignments live in [team.json](team.json). Reducing `--workers` queues the remaining roles. Each role receives its own attempt directory, scratch space and CPU allocation. The worker time limit covers proposal work. Independent verification continues after workers finish, one proposal at a time.

The team section and `GET /api/progress` show the most recent wave. The `roles` list has an entry for every assigned role, including those still queued. `team_run` identifies that wave, and `team_parallelism` gives its worker limit. Worker reports update the activity and obstacle fields. The snapshot ledger supplies the certified bounds.

Open `/#attempt-31` for a shared attempt or search the history by worker, role, lane, or attempt number. `GET /api/attempts` lists all assignments and reported contributions. `GET /api/attempts/31` includes the work summary, attribution sources, activity and individual evaluator decisions. An older run may record only its lane. Its shared report is still available. For work shared by several people, use `harness.py activity` with `--worker NAME` to record a dated update describing that person's contribution.

### Continuous campaigns on the workstation

The first 24-hour window started November 27 at 22:06:55 UTC from **433–666**. Its supervisor dispatches fresh eight-role waves from the latest certified snapshot. On reaching the window deadline, workers finish searching and the evaluator drains submitted proposals. While the certified bounds differ, a user timer opens the next 24-hour window from the latest snapshot after the previous service exits. Equality ends research. The window deadline and all accepted evidence survive a rollover.

Each role has four registered methods. Once all four have failed to improve that side of the interval, each new assignment calls for a fresh hypothesis until that bound improves. This history carries across 24-hour windows. The worker records the hypothesis and a cheap way to refute it in `work/APPROACH.md`. The next worker gets the outcome alongside earlier proposals. The integrator can also use fresh, independently checked proof sources to test whether their combination rules out additional cases. Only the clean evaluator can advance the interval.

The dashboard and `GET /api/progress` show the fixed deadline, supervisor heartbeat, attempts, wave count, retry reason and certified gains. The supervisor persists its state in `~/.local/state/sutro-4x4/campaign.json` and writes the final interval there. A failed wave backs off and retries. If all workers fail, the supervisor can run a registered native upper-bound experiment while waiting, then try one agent before resuming the full team. The original deadline survives a logout, service restart or reboot. The workstation's user manager has lingering enabled.

On this workstation `sutro-4x4-renew.timer` checks `sutro-4x4-campaign.service` every minute. The timer adopts a running window and recovers an interrupted one. It records window history, policy and latest certified snapshot in `~/.local/state/sutro-4x4/series.json`. Completed windows retain their individual state and event logs in that directory. Inspect scheduling with `systemctl --user list-timers sutro-4x4-renew.timer` and execution with `journalctl --user -u sutro-4x4-campaign.service`. To suspend both renewal and research deliberately, stop the timer first and then stop the campaign service. Re-enabling the timer resumes from disk.

Each new certified lower proof also triggers a one-core Rust search at the current cost and the next two open costs. It records the compatible product counts, distinct directions, and number of surviving read-count tuples in an `lb_native_frontier` attempt. Subsequent lower-bound workers receive its exact data path. The service budgets 45 seconds and enumerates up to 15,000 rows per cap. It reports partial results or counting limits explicitly and retries an interrupted scan once. Re-running it on the same accepted lower proof reuses its report. The dashboard exposes the measured survivors to people and agents.

When all eight workers have handed off their reports, the renewal timer also dispatches a native schedule search on one CPU. Each trajectory starts from a least-used compatible program among the frozen control and independently scored ties at that cost. The search saves its starting IR and names its source in the report. Each completed search sends its proposal to the evaluator. The next search can begin while that entry waits. The dashboard records these searches in the attempt history.

Keep repeated searches reproducible with source, a seed, final candidates and measured counters. In schedule searches, stream per-seed scores to one log and retain a witness for each improvement or structurally distinct tie that you intend to test. If the next probe needs the entire search pool, append it to a compressed archive with a seed index. Attempts 76 and 79 each generated over 240 MiB of intermediate search data within one wave. Attempt 97 generated over 50,000 individual intermediate files.

### Fast lower-bound experiments

Run the finite count search with the cached Rust launcher. It prints one surviving projected row per line, in deterministic order. For example, this command enumerates the seven rows at cap 430 under the exact-product, output-residency and operand-charge inequalities.

```sh
swarm_4x4/scripts/extremal-scan cases 430 --exact-tier-one --arrival --operand-charge
```

`extremal-scan cycles` checks all four-cycle tags. `--saturation` tests an additional research hypothesis. A result with this flag is conditional until the hypothesis has a program-level proof. The runner caches the optimized binary by source and compiler version. A team launch precompiles it once for all workers. Reproduce the native/Python output comparison and paired wall timings with `python3 swarm_4x4/scripts/benchmark_extremal.py`. Lean and the canonical scorer verify every proposed improvement.

The evaluator queue can reject an unchanged submission by comparing the frozen files byte for byte. When the comparison uses an older dispatch, the harness also checks the evaluator version, Git provenance, scoring inputs and certified direction. An unchanged submission gets a `REJECT_UNCHANGED` decision without a new score. In attempt 38, replaying the identical submission against its 428 control took about 15 ms with this check. The original queue held its lock for 103 seconds to perform four Lean builds. A modified imported lemma goes through the usual verification.

When only the number of survivors matters, use one Rust process for the entire sweep. Feed one cost cap and its flags per line. Counts come back in the same order.

```sh
printf '%s\n' '430 --exact-tier-one --arrival --operand-charge' '430 --exact-tier-one --arrival --operand-charge --min-products=40' | swarm_4x4/scripts/extremal-scan batch
```

These queries return 7 and 0. The second assumes at least 40 essential products. Workers can explore hypotheses using `--min-products=N` and `--min-q4=N`. An empty conditional search becomes a bound only after the hypothesis and its application to every valid program have been proved. Use `count` for a single query and `cases` to inspect survivors. Reproduce the pinned, paired throughput benchmark with `python3 swarm_4x4/scripts/benchmark_extremal_batch.py` and an optional available CPU number.

Use `--joint-tiers` to impose the four- and nine-cell operand and mixing inequalities. Use `--copy-charge` to include the additional constraints for copies of pure input directions at both thresholds. It implies `--joint-tiers`. For the current complete projection, use the three base switches as well.

```sh
for cap in 431 432 433; do
  echo "$cap --exact-tier-one --arrival --operand-charge --copy-charge"
done | swarm_4x4/scripts/extremal-scan batch
```

The counts are 0, 0 and 29. The optional saturation flag enumerates every admissible operand-cover size for a projected row. Compare distinct parent rows when comparing counts across that flag. A surviving row describes aggregate read counts. Only a fully scored program supplies an upper bound. Source and reference-check measurements for these flags are in [the joint-tier benchmark](scripts/extremal_joint_benchmark.json).

For an adaptive search, launch `swarm_4x4/scripts/extremal-worker` once per worker. Write one cap and its flags followed by a newline, flush stdin and read one integer line on stdout. Choose the next hypothesis using that result. Closing stdin ends the process. In 640 sequential requests, the measured round trip was 45.6 µs median and 273.6 µs at the 95th percentile on one core. [Adaptive benchmark](scripts/extremal_worker_benchmark.json)

The physical frequent-direction inequalities from attempts 144 and 147 give the current fast experiment. The exact predicate used in attempt 146 leaves zero count tuples through cost 446 and 32 at 447. The independent reference projection also applies the proved small-product visibility condition and leaves 23 at 447. The benchmark records the command switches, independent CP-SAT replay, and per-cap timings. [Frequent-direction benchmark](scripts/joint_reserve_frequent_surplus_benchmark.json)

```sh
joint_scan=$(swarm_4x4/scripts/extremal-scan --print-binary joint-reserve)
"$joint_scan" joint-reserve cases 447 --frequent-surplus
```

For the earlier rounded-cover projection, use the joint Rust scan with `--rounded-covers`. It combines the rank-loss read theorem with the operand-cover and reserve inequalities from attempt 122. It emits all fourteen counters in the order `c n0 n1 n4 m4 q4 t0 p q1 e4 r9 r16 r25 d`. The cap is inclusive. Resolve the compiled binary once per worker and invoke it directly when sweeping caps.

```sh
joint_scan=$(swarm_4x4/scripts/extremal-scan --print-binary joint-reserve)
"$joint_scan" joint-reserve count 443 --rounded-covers
"$joint_scan" joint-reserve cases 443 --rounded-covers
```

The rounded covers leave 18 tuples at cap 443. Nine have 35 products and 50 distinct operand directions, and nine have 36 products and 48 directions. Attempt 103's proposed parity exclusions still need a proof from the actual program graph. At a later snapshot, count first and intersect with new proved conditions before listing large result sets. [Rounded-cover inequalities and rows](attempts/attempt_0122_lb_operand_pairs_rounded_integer_covers/work/rounded_rows.json)

Use `--rank-loss` to reproduce the earlier projection through snapshot 100. Exactly 23 tuples survive at 443, all with ten high-address reads. At 444, 466 survive, including 23 with eleven high-address reads. Rust and independent CP-SAT enumeration agreed on every tuple at caps 440–444. Listing all cap-444 tuples took 1.58 ms median in the cached Rust binary and 824 ms in CP-SAT. [Rank-loss benchmark](scripts/joint_reserve_rank_loss_benchmark.json)

The base scan without flags replays the combined residency and cancellation constraints from attempts 80 and 89. The complete row sets agreed with CP-SAT at caps 437 through 441, with counts of 0, 0, 10, 223 and 2,169. Reproduce the baseline comparison from the repository root with `swarm_4x4/.venv/bin/python swarm_4x4/scripts/benchmark_joint_reserve.py`. [Baseline benchmark](scripts/joint_reserve_benchmark.json)

For the historical four-cell scan, use `--hall-cover` on its own to impose attempt 82's four-cell inequality for distinct operand arrivals. For example, `"$joint_scan" joint-reserve cases 440 --hall-cover` prints 41 rows. Each has exactly 20 reads above address 16 and eight above address 25. At cap 441 the scan emits 616 rows. The independent reference filters the complete CP-SAT solution set with the same mathematical inequality. [Hall scan timings and row hashes](scripts/joint_hall_benchmark.json)

Use `--two-final` by itself to reproduce attempt 99's Hall and final-write constraints. This gives 23 tuples at 441. [Two-final benchmark](scripts/joint_reserve_two_final_benchmark.json)

Each supervised worker has 5 GiB of memory for its complete process tree. Save the first measured result to `work/REPORT.md` before starting a larger search. For Lean, split expensive case analyses into independently checked lemmas or build one module at a time. The serialized external verifier has 11 GiB for a clean build.
