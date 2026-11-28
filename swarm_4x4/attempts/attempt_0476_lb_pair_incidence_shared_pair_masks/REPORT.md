RESULT       The punctured four-major inequality with a unit off-cut correction passes all 967,680 cases. The universal bound remains 448.
CHANGE       work/puncture.py removes one cut character from both the tagged visibility sum and the failure charge, then recomputes the eligible leaf and degree-two caps. Attempt 414 removed a character only from the failure charge. The new inequality permits one additional charge only on a non-major character outside the original cut and only for a leaf invisible at the pivot.
CHECKS       python3 work/puncture.py enumerated 1,365 major sets, every pivot on the cut, and all 16 tags by 16 inverse-functional masks.
DID NOT WORK The recomputed cap is short by one in all 780 violations. For majors {1,2,3,6}, pivot 4, tag 8 and functional 6, six visible cut characters all succeed and the eligible cap is five. All violations are in work/counterexamples.json.
RISKS        The probe checks an independent-star relaxation. A finite cap does not by itself exclude a program-cost row.
NEXT LEVER   Sum the unit charges against the actual capacities of the remaining characters after choosing the largest-capacity pivot.
