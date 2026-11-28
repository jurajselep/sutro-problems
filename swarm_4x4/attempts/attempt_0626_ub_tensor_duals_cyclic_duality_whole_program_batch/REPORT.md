RESULT       Best transformed program scored 678 after optimization. The new incumbent from attempt 607 scores 664.
CHANGE       Permuted the three matrix-multiplication index roles, reversed the product order, varied the reduction tree and exhaustively varied input replication. Greedy exact-cost lifetime coloring followed by native polishing.
CHECKS       Screened 1,572,864 distinct constructions in 4.539 seconds (346,518/s) across 12 distinct orderings, two reductions and 65,536 replica masks. The canonical scorer independently returned 799 for the direct winner and 678 after 9,920,051 trajectory proposals in 75 seconds.
DID NOT WORK The transposed full schedule gave the best initial cost but remained 14 above the latest record after polishing.
RISKS        The construction grammar uses 64 classical products. Initial allocation is greedy. Native trajectory proposals can revisit states.
NEXT LEVER   Use selective tensor adjoints within blocks and tier-aware physical coloring to preserve only the advantageous parts of each orientation.
