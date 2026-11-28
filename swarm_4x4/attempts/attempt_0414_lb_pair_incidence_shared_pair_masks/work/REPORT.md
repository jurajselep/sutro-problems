RESULT       The exact 16 inverse-functional masks give a one-character deletion bound on the four-major exactly-two cut. All 349,440 leaf/functional cases were enumerated. The certified cost remains 448.
CHANGE       work/probe.py tests a shared failure-charge subset across all excess leaves. Unlike attempt 348's per-leaf cap, this tests whether failures can be charged after deleting a common character or independently to both sides of a partition.
CHECKS       python3 work/probe.py checked 1,365 major sets and 256 tag/functional pairs each. Excess is confined to 15 major sets on three ten-character cuts. Each of those cuts has all 45 exact failure pairs.
DID NOT WORK A two-way partition meeting every excess leaf on both sides fails on all 15 excess major sets. work/counterexamples.json preserves all exact-pair witnesses for these sets.
RISKS        This finite relation needs the program's per-character failure capacities to constrain real graphs. Kernel replay is pending.
NEXT LEVER   Charge the excess to the actual per-character capacities after dropping the character with the largest capacity.
