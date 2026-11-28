RESULT  The independent CP-SAT and cached Rust full row sets both yield 0, 0 and 38 projected rows at caps 443, 444 and 445 under the strict incidence constraints.
CHANGE  Added opt-in --strict-incidence to the shared scanner and its CP-SAT parity benchmark. Frozen row diagnostics, the minimal cap-444 exclusion sets and per-counter distributions are in work/.
CHECKS  The Rust boundary and case/count tests pass. All 15 native and launcher samples match three full CP-SAT runs per cap. The original rounded counts remain 18, 305 and 2635.
DID NOT WORK  The new cut alone leaves 38 rows at 445. Every one has R16=20, R25=10 and E4=12, with the physical distinct direction count pinned by its paired and combined covers.
RISKS  This experiment measures the 14-counter relaxation. The campaign numerical bound requires the program-level theorem and checked integer contradiction.
NEXT LEVER  At cost 445, study the seven tight (P,D) groups listed in the benchmark or the last high read above address 25.
