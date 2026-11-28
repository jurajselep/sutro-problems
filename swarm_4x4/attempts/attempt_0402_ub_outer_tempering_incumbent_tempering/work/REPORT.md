RESULT       Best canonical score 665, tying the frozen incumbent. candidate/best_4x4.ir is byte-identical to the frozen snapshot.
CHANGE       work/window.py jointly chooses operation order, equivalent-replica edges and exact physical coloring in the 402-unit suffix [69,137), using zero-based instruction indices. It fixes the full live-in values and addresses and the sixteen output values. The fixed-boundary probes also pin output addresses.
             Attempt 339 swept tier-one owners. This formulation conditions on the full set of values in the four cheapest cells on both sides of the A13 capture. It permits up to fifteen reduction trees on selected outputs, optional relay changes and pooled capacity by tier when exit addresses can move. Exit reads are charged individually.
CHECKS       Fixed-order, pooled-exit, full-tree, optional-copy, frontier and split-charge positive controls proved 665 in their respective domains. A composite tie made from five disjoint operation swaps also scored 665. The locked independent evaluator and cached-Spec Lean theorem passed both the control and composite tie. Each Lean check reported only propext, Classical.choice and Quot.sound.
DID NOT WORK At cap 664, 16 branches proved INFEASIBLE.
             c12-last, c22-first, c33-frees-a03-exact, c33-frees-a03, charge-left, double-a13-b32-first.
             double-a13-local, early-c13-c23, early-c13-merge, fixed, indexed-frontier, late-b33-a13.
             pooled-fixed, postpone-c13, quick, twin-outputs.
             30 branches returned UNKNOWN. Complete-program lower bounds follow.
             a03-exchange=646, a03-tier2=638, a03-tier3=641, c33-frees-a03-wider=617, capture=622.
             charge-a13=643, charge-balanced=647, charge-right=636, cut=650, double-a13-b31=653.
             double-a13-wide=653, early-a03-late-a33=628, early-cheap13=621, frontier-locked=656, frontier-trade=651.
             full-tree-reroute=628, full-tree=645, indexed=656, late-spill=632, one-copy-cheap13=625.
             pooled-noroute=647, pooled-omit=648, pooled-seam=632, rejoin-c13=650, relay-a13=643.
             retime=625, spillfree=625, staged-a03=628, tie-exit=637, tie-frontier=644.
             The first two commands targeted an optional copy still read by the frozen suffix. The reruns either extended the window to cover all those reads or made that copy mandatory.
RISKS        Exact results apply to the enumerated branches, including their operation-position, routing, frontier and tier restrictions. The unrestricted window remains unresolved. Commands and logs are indexed in work/REPRODUCE.txt.
NEXT LEVER   Enumerate and join two independently optimized suffix halves keyed by exact tier and outstanding consumer sets for the values live across the A13 capture.
