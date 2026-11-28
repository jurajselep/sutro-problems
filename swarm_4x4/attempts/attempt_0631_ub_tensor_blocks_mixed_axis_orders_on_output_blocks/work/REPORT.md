RESULT       Mixed block schedules reached a canonical score of 671 after polishing. The incumbent is 664.
CHANGE       Constructed two independent tensor-axis orders within row, column and checkerboard output blocks. Compared concatenated and interleaved blocks and all 8,192 tested input-replica masks.
CHECKS       Deduplicated full orderings before screening. Exactly 1,769,472 distinct constructions took 4.464 seconds (396,386/s). All 216 distinct family winners passed the full polynomial scorer in 0.0562 seconds (3,841/s). Independent scorer returned 818 for the raw winner and 671 after 10,473,456 native trajectory proposals in 80.01 seconds.
DID NOT WORK Physical polishing closed 147 cost units but stopped seven above the record.
RISKS        Input replication masks vary only the first thirteen left inputs in this subexperiment. Counts distinguish direct construction checks, full symbolic checks and repeatable local proposals.
NEXT LEVER   Preserve incumbent live ranges when changing a block order, and screen both input sides for profitable copy splits.
