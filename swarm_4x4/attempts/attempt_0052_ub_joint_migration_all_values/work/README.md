# Global copy placement for fixed Sutro traces

`migrate.py` jointly assigns the storage tier for every live segment of a fixed arithmetic DAG. A virtual copy costs the old tier only when the source and destination tiers differ. Within a tier, consecutive segments are merged before materializing the physical IR. Interval coloring then assigns concrete addresses. Each emitted witness is evaluated using the repository verifier, and its integer score must match the optimization objective.

The solver uses HiGHS in native code with one worker. Python builds the sparse problem and decodes candidates. `--mode inputs` inserts optional relocations before each input read. `--mode all` includes products and sums. `--stride N` adds placement opportunities for all eligible live values every N original instructions. Seven tiers, the specified operation order, the stated split points, fixed within-slot transfer order, and one storage location per semantic value define the search space. Existing forked copies collapse into one chain, so such a seed can have an infeasible tier hint. A fractional LP bound applies only to the supplied model, and floating-point bounds do not certify the Sutro challenge lower bound.

Run from the repository root, setting `work` to the directory containing these two scripts.

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
seed=swarm_4x4/attempts/attempt_0040_ub_outer_schedule_early_output/work/best_early_outer.ir
swarm_4x4/.venv/bin/python "$work/migrate.py" . "$seed" "$work/control.ir" --mode inputs --goal 667
swarm_4x4/.venv/bin/python "$work/migrate.py" . "$seed" "$work/candidate.ir" --mode all --stride 4 --goal 665
```

The initial positive control emitted a symbolically verified 667 solution. The input-only models at stride 0 and stride 4 had integral LP optima of 667. `adjoint.py` also generates genuine reverse-mode transposes of a seed. On this seed, the transpose for A cost 799 and the transpose for B cost 787 using no inserted copies.

## Fixed-trace certificate

`boundaries.py` includes all gaps between the original arithmetic operations, allows arbitrary address tiers with `--unbounded-top`, and also checks occupancy immediately after each operation. `certify.py` checks its dual by integer arithmetic. The copy model permits one live location per semantic value. `post-runs.sh` produces a certificate and replays it for each trace. To replay the accepted model on the 666 seed alone, from the repository root:

```sh
seed=swarm_4x4/attempts/attempt_0048_ub_outer_tempering_outer_667_tempering/candidate/best_4x4.ir
OPENBLAS_NUM_THREADS=1 swarm_4x4/.venv/bin/python "$work/boundaries.py" . "$seed" "$work/post-48.npz" --unbounded-top --replay
```
