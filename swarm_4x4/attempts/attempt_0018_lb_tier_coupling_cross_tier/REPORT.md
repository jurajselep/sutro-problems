RESULT       Unconditional candidate LB 379, up one from 378. The private Lean source compiles.
CHANGE       LowerBound.lean proves 3 N₄ + M₄ + QNZ₄ ≥ 89. For QNZ₄ ≤ 4, use the output split at k=5 and bound the effective dimension by 8. For QNZ₄ ≥ 5, the k=13 prefix needs 32 dimensions. Monotonicity charges N₄ in tiers 0 and 1.
CHECKS       An exact CP-SAT minimization (work/probe.py 0 1 4 9 16 25) gave OPTIMAL 379. Direct lake env lean on the candidate LowerBound.lean passed against the incumbent dependency oleans.
DID NOT WORK Adding the two-segment constraints only at S=0, 1, 9, 16, or 25, one tier at a time, left the relaxation at 378.
RISKS        The private check uses the cached dependencies from lean_proj. The coordinator owns the clean rebuild and promotion.
NEXT LEVER   Strengthen the k=5 suffix bound in the QNZ₄=5 equality case by accounting for quadratic inputs that are already finalized outputs.
