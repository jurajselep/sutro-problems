RESULT The Rust filter screened 1,594,109 distinct paired block rotations of the 666 witness. The best separately price-checked order among the shortlisted 192 had a lower bound of 667.
CHANGE Apply exact integer dual prices incrementally to instruction-order changes and train additional price vectors on the shortlisted orders.
CHECKS The independent seed LP returned 666. Eight passes screened the same 1,594,109 orders. The first pass tested 47.9 million pairs/s and the eighth tested 5.3 million/s with 22 duals. The pipeline completed 192 LP checks in 11.0 seconds wall time (17.4 complete shortlisted checks/s).
DID NOT WORK At cutoff 665 the eighth pass still retained 875,916 possible orders. Each of the 192 independently checked duals excluded its order at 665.
RISKS The fixed-seed, two-block neighborhood and finite shortlist leave other orders and changes to the contraction graph open.
NEXT LEVER Choose candidate orders for exact pricing using distinct high-cost partial-sum lifetimes, then include changes to copy placement.
