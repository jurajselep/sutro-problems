# The cap-448 (37,48,0) tuple

Attempt 219 reports nine surviving scalar rows with this product/direction pair. The older (35,50) and (36,48) pairs fail the strict incidence bound in the accepted proof. The argument below excludes (37,48) within the graph model, including physical branching. It uses the full binary rank of each character adjacency, as opposed to the raw number of selected directions. Attempt 181 charged positive slack for (39,43,0) using weighted nullity. Here the inverse failure bound first forces zero **rank slack** at (37,48), so the path/cycle argument applies to the true adjacency.

## Slots, rank slack, and inverse leaf failures

Use one ordered tag list from the exact output expansions. Restrict the full tags to the four-dimensional field pencil to obtain the four-bit tags. The factorization is Ω_f = U G_f Uᵀ with the same physical direction map U. On an unordered pair, the adjacency entry is the XOR of the selected physical slots. A repeated pair can be merged into one with the XOR of their restricted tags, including when that XOR is zero. A zero restricted tag can be deleted. Either operation gives a 36-slot list with the same pencil expansions and a cover of size 48. The tagged version of StrictIncidence.strict_cover contradicts this saturated count. The Lean proposal proves both reductions on the exact list. The exact collector gives nonzero wedges, hence distinct, nonzero endpoints in each slot.

Write a_f for the number of raw active vertices and r_f for the binary adjacency rank. Let H count the characters with r_f ≥ 34, set F to the sum of inverse-pairing failures of physical leaves over characters with r_f = 32, and let B be the sum of physical degree excess above two. All fifteen ranks are even and at least 32. The vertex incidence budget is
```
Σ a_f + 2B ≤ 4D + 8P = 488.
```
Indeed degrees one and two see at most 8 and 12 characters, degree three at most 14, and degree d ≥ 4 at most 15 ≤ 8+2d. Thus with N = 26−B nonleaves and 22+B leaves (by the degree sum),
```
Σ(a_f−r_f) + 2H + 2B ≤ 8.
```

For rank 32, the restriction of U to im G_f is an isomorphism, with right inverse G_f Uᵀ Ω_f⁻¹. Thus a selected leaf i with e_i in im G_f succeeds in the inverse pairing with its unique neighbor. In particular a failed leaf must be in a singular connected component of the active graph. The component's leaves number at most 2 plus its degree excess, by connectedness and the handshake identity. Its degree excess is bounded by B, since every parity edge is backed by a physical slot. The number of singular components is at most a_f−r_f. Hence
```
F ≤ (2+B) Σ_{r_f=32} (a_f−r_f) ≤ (2+B)(8−2H−2B).
```
The fixed inverse functional of each nonzero-tag leaf has at least two failures (InversePairingCharacter.minimum_failures). Therefore (22+B) max(0,2−H) ≤ F.

For H=2, MajorLeafCuts.two_cut applies to the set of rank-major characters. Its catalogue only needs the set and the fixed inverse functional. It gives seven nonzero cut characters on which every leaf tag with all failures inside the major set is dark. Each tag sees at most four cut characters. Two tags see at most six because twice the union indicator is the sum of the two indicators and their XOR indicator. A branching vertex sees at most seven, charged by at least one unit of B. A leaf lit on the cut has a failure outside the major set somewhere and is charged four units against F. Rank demand on the cut gives 224 ≤ 6N+B+4F. For H=3, three_cut gives one nonzero character annihilating every compatible leaf tag, so 32 ≤ N+F. These arguments use r_f ≥ 32 only for the rank demand, so are valid even if a rank-32 character has raw active size above 33. The numeric cases H≤3 are impossible. Thus H=4, B=0, Σ r_f=Σ a_f=488, and every active adjacency is nonsingular. This also saturates the sum of local degree-one and degree-two visibility ceilings, so all adjacent tags at a bivalent vertex are distinct and nonzero.

## Weighted transfer and path/cycle bound

The adjacency of the simple physical graph now decomposes into paths and cycles, with exactly D−P=11 paths. On every binary character, any maximal active run must have odd edge length, since the adjacency of an even-edge path is singular. A fully active cycle is singular by its row sums. ParitySupport.path_tail_even then forces every full path to have odd edge length. For two adjacent tags simultaneously selected, a triangle necessarily has an even active run or is fully active, so no triangle occurs.

Over GF(16), take the rank-one spectral projector of the companion matrix onto its eigenvalue α. In the pencil basis 1, C, C², C³ its coefficients are proportional to α³+1, α², α, 1, by dividing x⁴+x+1 by x+α and normalizing at α. These coefficients form a binary basis, so every nonzero slot tag yields nonzero weight. The specialized Ω has rank 8. Let δ be the weighted adjacency nullity, J_f the binary inactive set, and L_f the codimension of the projection of its weighted image to J_f.

Even when a_f is 34, U restricted to the active coordinates has rank 32, since it contains the image of Ω_f. Its extended-field kernel there has dimension a_f−32. Restriction of the inactive projection to ker U ∩ im G has image dimension at most |J_f|−L_f and kernel dimension at most a_f−32. Thus its dimension is at most D−32−L_f. This bounds the rank lost by left multiplication by U. Symmetry and im(GUᵀ) ⊆ im G give the same bound for the other multiplication. Therefore for each f,
```
8 ≥ D−δ−2(D−32−L_f).
```
Summation gives 30δ−4Σ L_f ≥ 30(56−D) = 240.

Each weighted path is nonsingular, by endpoint expansion along its perfect matching. A weighted cycle has defect at most two if even, and one if odd, by a largest even principal path minor. In a 4-cycle, the two equal-bit equations on adjacent edge pairs select at least three nonzero characters. Any nonempty paired pattern is either fully active or contains an even run, so on every such character the entire cycle is inactive. A defect-two cycle therefore spends at least six units of summed projection loss. For a 6-cycle, the three equal-bit equations give at least one nonzero character and at least two units of summed loss if defect two. ParitySupport.cycle_defect now gives 30δ_C ≤ 9|C|+4Σ_f L_{f,C} on every cycle. Projection losses and nullities are additive by component, and paths contribute no defect.

The eleven paths consume at least 22 of the 48 vertices, leaving at most 26 cycle vertices. The summed component inequality gives 30δ−4Σ L_f ≤ 234, contradictory to 240. This final bound is independent of whether any weighted cycle is singular. The rank-major failure estimates allow higher binary ranks and force precisely the regime where attempt 103's path and cycle analysis applies.

## Replay boundaries

The binary and weighted dimension arguments and the component decomposition above are mathematical derivations. The candidate Lean files verify the actual-slot reduction, attempt 103's odd-run and scalar cycle lemmas, and the new scalar rank-slack contraction. The universal program theorem remains 448. The C++/Python probe was an earlier relaxed check with H unconstrained, not needed for the exclusion. It tabulates short components using the standard polynomial-basis field weights. This is an invertible linear relabeling of pencil tags and permutes the fifteen binary characters, so the per-component aggregate bounds are invariant.
