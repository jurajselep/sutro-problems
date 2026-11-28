RESULT  The cached Rust scanner and independent CP-SAT model exactly agree on all 14-counter tuples at caps 445–448, yielding 0, 0, 32 and 622 under the frozen #147 floor.
CHANGE  Commit 57592de adds --frequent-surplus, four regression tests in the Rust scanner, and reproducible CP-SAT equality, ordered row hashes and single-core timings.
CHECKS  Every case and count matched. Direct native medians are 1.22, 1.37, 1.62 and 2.42 ms. CP-SAT medians are 12.25, 19.39, 75.32 and 540.55 ms.
DID NOT WORK  Counting the derived P≤38 floor as part of frozen #147 would miss nine genuine relaxation rows at 447 and 120 at 448. All differences have c=0,P=38. The separate CP-SAT reference has 23 and 502.
RISKS  Counter rows describe a relaxation. Numerical certification remains the responsibility of the frozen Lean certificate and gate.
NEXT LEVER  All 32 at 447 have R25=10,R16=20,E4=12. The nine additional boundary rows and complete (c,P,D) grouping are in the persisted benchmark.
