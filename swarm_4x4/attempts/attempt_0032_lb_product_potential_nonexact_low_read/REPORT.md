RESULT       The candidate proves 425 for every valid program, up two from 423. The private gate reported a 242-point gap to the 667 program.
CHANGE       Generalized the existing backward telescoping bound in SpaceTime.lean to retain the essential product count P. Each such product requires a subsequent low-rank quadratic read. The creation hierarchy already forces 32 high-rank reads. Their disjointness gives Q_0 ≥ P + 32.
CHECKS       The private Lake build completed all 42 jobs. The locked gate reported lb=425, ub=667 and axioms_ok=true. The CP-SAT probe also reached 425, with 38 essential products and 70 quadratic reads.
DID NOT WORK This inequality admits a 425 assignment with 14 multiplication reads above address four and zero quadratic reads there. The refinement alone cannot eliminate it.
RISKS        The 38-product assignment satisfies the integer relaxation. An actual program realizing it remains unknown.
NEXT LEVER   Couple P to the tier-one quadratic count using exact backward liveness. The corresponding inequality for the exact essential-product list already exists. Transferring the operand-cover argument to that list projects 428 in the integer relaxation.
