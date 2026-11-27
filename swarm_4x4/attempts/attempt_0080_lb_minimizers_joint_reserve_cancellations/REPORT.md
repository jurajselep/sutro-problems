RESULT       The complete private Lean theorem proves a uniform lower bound of 439. The combined integer projection has no rows at 438 and ten at 439.
CHANGE       Apply the nine-cell last-product exit-or-spill theorem from #72 to the paired operand incidence and quadratic cancellation reserve from #73. The same nine-cell multiplication budget sharpens the four coefficients in their simultaneous trace inequalities.
CHECKS       Both source trees are frozen by hashes in work/sources.txt. The merged LowerBound.lean compiles with the pinned Lean 4.36 toolchain. work/joint_439.py explicitly enumerates all integer projections at 437 through 440.
DID NOT WORK Either source in isolation retained cap-438 rows. Extending the same coarse paired and combined covers to 16 and 25 cells retains all ten cap-439 tuples.
RISKS        The ten remaining tuples only specify counts. The textual upper witness in this attempt is the incumbent copied by the harness.
NEXT LEVER   All ten tuples require R16=20 and R25=8 at once. Condition the extra read above 25 on its position relative to the last two unread inputs in the sixteen-cell cut. A joint R16+R25 floor of 29 would remove all ten.
