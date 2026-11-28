RESULT       The joint annihilator and exactly-two cut fails a unit-charge bound in 37,560 annihilator-branch leaf/functional cases. The replay preserves every witness.
CHANGE       work/probe.py builds the 16 exact attempt-167 functionals and combines the attempt-165 exactly-two character cut with the annihilator set, unlike attempt 229's full-span cut.
CHECKS       python3 work/probe.py enumerated all 1,365 four-major sets to select the annihilator branch and tested every tag and functional for that branch.
DID NOT WORK The uniform bound joint visibility ≤ eligible-leaf cap + outside-major failures has 37,560 counterexamples in work/counterexamples.json.
RISKS        The witnesses are local tag/function assignments. A graph-level exclusion needs a proved weighted capacity using those assignments.
NEXT LEVER   Check the sharper conditional caps for each annihilator type and combine the exactly-two and annihilator demand.
