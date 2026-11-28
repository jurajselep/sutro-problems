RESULT       Exact positive-integer visibility cuts exclude all 3,003 major masks of the five-major (36,52) family in the independent-star relaxation. The certified cost remains 448.
CHANGE       The accepted sum bounds the number of incompatible leaves by four. A new major-weighted cut charges at most 30 eligible leaves, four general leaves, 17 double stars and one quadruple star. Binary weights cover 2,793 masks; weights up to four cover the other 210.
CHECKS       work/cuts.py enumerates all binary cuts. work/dual.py uses LP for search and checks every returned integer cut by exact arithmetic.
DID NOT WORK Binary weights alone leave 210 masks.
RISKS        Lean transfer and certificate replay are pending. This exclusion addresses one family.
NEXT LEVER   Replay the exact weighted cut and transfer its local bounds to the actual program's stars.
