RESULT      Cost ≥447 passes a clean 93-job Lean build. A stronger necessary tier floor removes nine of 32 cap-447 counter rows.
CHANGE      Added SmallProductTierCovers and used its S=4 and S=9 tier and creation-reserve inequalities in the 447 cost theorem. The five-unit cover surplus applies under P≤38 or the original strict visibility inequality.
CHECKS      From-source build, byte-identical locked Spec and CheckGate, seven axiom reports using only allowed axioms, and explicit 121→122 at (c,P)=(0,38). CP-SAT full row counts at caps 445–448 are 0,0,23,502 compared with 0,0,32,622. See work/clean_axioms.log and work/project.json.
DID NOT WORK      This floor changes only at (0,38), by one. There are still 23 rows at 447, so the stronger tier theorem alone gives the same numeric score.
RISKS       Surviving integer rows are necessary-condition projections. Physical programs with those counters need not exist.
NEXT LEVER  Apply a physical incidence obstruction to the five remaining (P,D,c) profiles and certify that obstruction before using it in a higher cost theorem.
