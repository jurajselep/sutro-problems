RESULT  StrictTierCovers.at_tier and StrictTierCovers.creation_reserve compile for every valid program. The candidate retains the existing certified cost of 443 pending the integer lower-bound integration.
CHANGE  The shared cover floor is max(120+c+ceil(c/4),121 if P<40 else 120). All ten four- and nine-cell cover restrictions admit this floor, including clean Hall and creation reserves.
CHECKS  Lean v4.36.0 checked both program-level statements without warnings. StrictIncidence.strict_cover and the frequency bound are applied to the same operand cover. The new floor increases by at least one for each additional frequent direction.
DID NOT WORK  Applying strictness only to the combined covers misses feasible cap-444 projections. The clean Hall and paired constraints are also needed in the compact certificate.
RISKS  The 445 goal still requires a checked integer projection over program counters and the independent score gate.
NEXT LEVER  Combine these at-tier consequences with the integer certificate and the incumbent rank-loss and finalization cuts.
