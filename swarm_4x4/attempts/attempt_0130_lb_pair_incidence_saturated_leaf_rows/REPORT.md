RESULT  Lean verifies three saturation consequences. This helper retains the 443 claim pending the independent inverse-action contradiction.
CHANGE  SaturatedLeafRows.lean proves each nonzero character has exactly 32 active directions, every row is selected by some character, and there is a unique oriented degree-one endpoint when D>P.
CHECKS  Lean v4.36.0 compiled all three lemmas without warnings. Both operand positions contribute to the endpoint multiplicity, ruling out a self-loop leaf.
DID NOT WORK  D>P alone gives no guarantee that a leaf direction is a standard input basis vector. The theorem applies to every physical endpoint without this assumption.
RISKS  The numerical integration must obtain the spanning premise for the exact same row labeling used in the selected quadratic-form expansion.
NEXT LEVER  Use invertibility to test the neighbor shared by three characters selecting the leaf row.
