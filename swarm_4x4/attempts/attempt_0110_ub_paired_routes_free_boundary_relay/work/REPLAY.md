# Paired capture and relay experiment

The seed takes attempt 108's early k=0 panel interchange and the B[3,1] two-hop relay from attempt 106. The original IR is panel_108.ir. The combined, independently priced IR is panel_relay_665.ir.

From the repository root, run the following commands with the attempt directory assigned to $attempt.

```bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
swarm_4x4/.venv/bin/python "$attempt/work/rebuild_seed.py"
(ulimit -v 3000000; timeout -k 3 176 nice -n 10 taskset -c 19 swarm_4x4/.venv/bin/python "$attempt/work/free_boundary.py")
```

Each schedule chooses capture positions and per-product sources for A[1,3] and B[3,1]. Local swaps move operations across those captures. A dependency check rejects an order before it reaches the solver. Native HiGHS allocates address tiers over the whole program, so each value live across a capture has the same assignment on both sides and the solver can choose all live-in and live-out placements. The run uses eight address tiers and retains placements with cost at most 665. A canonical symbolic evaluation checks every retained placement.

The search log's strict_cutoff count includes any solve that returned no assignment and a bound or sentinel at least 666. Treat that count as a search outcome. The heuristic covers a sample of joint copy placements and local arithmetic orders. occupancies.json records which input/relay/copy address tiers and which semantic owner of physical address 1 appeared immediately after each second copy among the retained placements. A signature's occurrence does not establish uniqueness of the placement.
