RESULT: Retained the exact 667 witness. Joint replica placement and schedule search lowered the independent outer-product seed from 678 to 675, then to 671.
CHANGE: work/search.py solves a column-generation LP across all 32 input routings and all SSA value tiers jointly. Each input can keep its home, split arbitrary subsets of reads to one copy, use selected two-hop routes, or preserve its original route. A fixed arithmetic order determines demand times. Seven separate tier capacities apply after each event. work/batch.py reorders physical operations subject to hazards. work/splice.py permutes row, column, and contraction indices beyond a schedule cut and reconstructs the resulting SSA dependencies.
CHECKS: work/audit.py verified 249 four-by-four IR files, 138 distinct by SHA-256, across sutro-problems-optimizer, sutro_bend, and sutro_rl. Their respective minimum scores were 675, 675, and 667. The upstream symbolic scorer verified candidate/best_4x4.ir at 667, work/out.ir at 675, work/out_trial_017.ir at 672, and work/out_trial_009_trial_034.ir at 671. Every saved improved witness passed exact interval coloring, symbolic verification, and distinct written output checks.
DID NOT WORK: All 160 control and dependency-preserving schedule trials returned an exact rational dual lower bound of 667 in the tested model, with 246,204 jointly selectable per-value alternatives per trial. Of 400 sampled schedule splices, 112 constructed valid allocated traces (99 distinct parameter tuples). Each priced lower bound exceeded 666, spanning 666.5 to 672. The 670 RL and 668 coalesced seeds also attained their replica-model lower bounds.
RISKS: These lower bounds certify the enumerated seven-tier neighborhoods only. Copy times, available routes and arithmetic schedules are restricted. The sibling audit covered readable text IR with a 32-address header.
NEXT LEVER: Allow a product to move across a partial-output frontier while changing the associated reduction tree and rerouting both multiplication operands together.

Reproduce from the repository root with swarm_4x4/.venv/bin/python and OPENBLAS_NUM_THREADS=1. In the commands below W denotes this attempt's work directory.
    python "$W/audit.py"
    python "$W/batch.py" 160 5
    python "$W/splice.py" 400 6
    python "$W/search.py" swarm_4x4/attempts/attempt_0015*/work/best_denovo_verified.ir "$W/out.ir" --log "$W/out.jsonl" --two --limit 22
    python "$W/batch.py" 75 4 "$W/out.ir"
    python "$W/batch.py" 52 5 "$W/out_trial_017.ir"
    python "$W/batch.py" 48 3 "$W/out_trial_029.ir"
    python "$W/batch.py" 48 3 "$W/out_trial_009.ir"
