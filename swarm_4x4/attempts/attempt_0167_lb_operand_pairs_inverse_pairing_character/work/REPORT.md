RESULT  The Lean kernel proves that every operand pair induces one four-bit inverse functional across all fifteen nonzero characters. On every visible nonzero tag it misses at least two characters.

CHANGE  InversePairingCharacter.lean checks the GF(16) inverse code against matrix inversion, expands each inverse form in four basis forms, and constructs the common functional from four operand pairings. Its degree_one_failures theorem specializes minimum_failures to this explicit functional.

CHECKS  The pinned Lean kernel accepted the full module. The five public results use propext and, for inverse formulas, Quot.sound. Independent Python replay checked 4,096 actual pairings and 240 tag/functional combinations. Every nonzero tag has the same failure distribution: 2, 4, 5, 4, and 1 functionals with 2, 3, 4, 5, and 8 failures respectively.

DID NOT WORK  A three-failure lower bound per individual leaf is false. Exactly two functionals per tag attain two failures.

RISKS  A total-cost improvement still requires linking the failures to graph capacity across actual program rows. This helper proves the individual-leaf constraint used in attempt 165.

NEXT LEVER  Combine degree_one_failures with the per-character capacity of a 33-active-vertex graph from the shared-image proof in attempt 163, testing each remaining cost-447 parameter group.
