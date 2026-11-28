# Common inverse forms on disconnected components

For each nonzero selector (s), let (A_s) be the tagged graph's symmetric alternating adjacency over (mathbb F_2). A physical operand map (X) must satisfy (X A_s X^T=Omega_s), with the same (X) for all selectors. The target (Omega_s) has rank 32.

If (A_s) has rank 32, (X) is injective on its image. The vectors (A_sX^TOmega_s^{-1}XA_s v) and (A_s v) belong to that image and have the same image under (X). Thus (A_sH_sA_s=A_s), where (H_s=X^TOmega_s^{-1}X). The checked table of target inverse columns expresses all (H_s) as linear combinations of the same four alternating forms. This argument also applies when only some selectors have rank 32.

Writing the independent entries of these four forms as unknowns gives binary linear equations. A list of contradictory equations certifies exclusion when their coefficients cancel and their right sides add to one. The graph adjacency is block diagonal on its connected components. Constraints restricted to a component involve only that component's unknowns. Conversely, solutions to all component systems extend to the whole linear system by setting cross-component entries to zero.

For each graph, the certificate archive supplies contradictory subsystems and one assignment on a maximal compatible set of selectors. If a set of removed selectors misses the selectors of any contradictory subsystem, that subsystem still applies. Independent replay enumerates every removal set smaller than the reported minimum and verifies the attaining assignment by matrix multiplication. Allowing a selector to be exceptional relaxes its equations completely. A feasible relaxed assignment alone supplies no physical operand map.

The isolated cycle with edges tagged (1,12,1,13) already fails at selectors (1,4,5,6). The Lean theorem replays seven entries on this component. The whole-graph minimum of nine exceptions was checked by exact binary arithmetic in Python. Further work is required to force comparable components in every surviving physical count profile.
