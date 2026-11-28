# The (39,43,0) frontier tuple

The complete attempt-175 frontier places this tuple at cap 448. The argument uses the exact product list regardless of the frequency counter. Fix the companion pencil and take the full tags of attempt 103 from the sixteen output witnesses. Restrict each full tag to its contractions against the four pencil basis matrices. The character bit of that restriction gives the coefficient on the same physical slot. Use the fixed rank-one field specialization from attempt 156. Its four basis coefficients (9,4,2,1) are a binary basis of GF(16), so a restricted tag has zero weight exactly when it is zero. There is one vertex per distinct semantic direction appearing in the exact slot list and one physical edge per slot. The exact nonzero wedges exclude zero endpoints and self-pairs.

## Four units of slack

For each unordered pair, XOR the restricted tags over all its slots. Its binary adjacency entry is the character bit of that XOR. Its field weight is the contraction of that XOR. Define the active support of a binary character to be the vertices incident to a nonzero adjacency entry after XOR. Let A_f be its size and let r_f be the adjacency rank. Since the exact expansion is U G_f Uᵀ and the nonzero-pencil target has rank 32, r_f ≥ 32. Define B_f=A_f−r_f. This is additive over components even when adjacency cancels on a component.

Let d_v count physical slot incidences. Put q_v equal to the number of characters where v is active after XOR. With k distinct neighbors carrying nonzero collapsed tags, q_v ≤ 16−2^(4−min(4,k)). In particular q_v ≤ 4+4d_v. Double counting yields
$$
\sum_v (4+4d_v-q_v) + \sum_f B_f + \sum_f(r_f-32)
  =4(43+2\cdot39-120)=4.
$$
As there are only fifteen nonzero characters, degree at least four costs at least five. Each degree-three vertex (branch) costs at least one. If any edge is repeated, each of its endpoints of degree two or three has at most d_v−1 distinct neighbors, so each endpoint costs at least four. This also excludes repeats whose XOR remains nonzero. With repeats gone, a zero restricted tag on any edge similarly costs at least four at each endpoint (eight at degree one). Full zero tags are in particular restricted zero. The physical graph is therefore simple and all physical edge weights are nonzero. For component C write b_C for its branch count, B_C for summed binary adjacency deficiency and I_C for summed local incidence loss after deducting one unit per branch. Then sum_C(b_C+B_C+I_C) ≤ 4.

## Projection lower bound

Let G be the weighted adjacency, δ its nullity, J_f the inactive vertices and L_f the corank of the projection of im G onto J_f. The active columns of U span dimension 32 because the binary target is invertible. Over GF(16), the kernel of U supported on the active columns has dimension A_f−32. Hence dim(ker U ∩ im G) ≤ |J_f|−L_f+A_f−32 = 11−L_f. By symmetry and transpose invariance this intersection bounds the loss in each of the two multiplications by U and Uᵀ. The resulting target has rank eight. Therefore δ ≥ 13+2L_f for each f. Writing L=sum_f L_f gives 30δ ≥ 390+4L. All weighted and binary defects used below are additive over physical components.

## Path and cycle upper bounds

For each component with n vertices and e edges we show
$$
30\delta_C \le 9(2e-n)+4L_C+18(b_C+B_C+I_C).
$$
For paths, leaf elimination repeatedly gives nullity zero if n is even, one otherwise. For n≥7 the base term suffices. At n=3 both tags are selected together by at least four characters, and each gives an active three-vertex path of rank two. At n=5 any equal consecutive restricted tags incur four local loss units. When adjacent tags are distinct, if B_C were zero all selected runs would be odd. Attempt 103's odd-run argument then forces odd edge count, a contradiction. In either case there is at least one slack unit to pay the short-path gap.

For cycles, an even principal path gives defect at most two for even n and at most one for odd n. The base term suffices for odd n≥5 and even n≥8. A triangle selects any two given edges together on at least four characters, and each such selection has rank two on three vertices. For n=4 or 6 and defect two, pair consecutive edges and take characters where both bits in each pair coincide. There are at least three such nonzero characters for n=4 and one for n=6. When the selection is empty each contributes two to L_C. Otherwise a proper selection has an even-length run, or the whole even cycle is selected. Either gives at least one to B_C. Thus L_C+2 B_C ≥ 6 or ≥ 2 respectively. Substituting this into attempt 103's scalar cycle bound gives 30δ_C ≤ 9n+4L_C+8B_C, which is stronger than required.

## Branched components

A branch component has maximum degree three and b in {1,2,3,4}. An upper bound on weighted nullity comes from a set of coordinates whose zero values force the rest zero in a kernel vector. When a known vertex has exactly one unknown neighbor, its row equation forces that neighbor to zero because the weight is nonzero.

If there is a leaf, start from it, costing one coordinate, and force its neighbor. Otherwise start from the two coordinates of any edge. At each boundary vertex in the current known set there is a known neighbor. A degree-two vertex can force its last neighbor. A degree-three vertex with two unknown neighbors seeds one of them and forces the other, paying at most once per branch. Connectivity ensures progress up to the whole component. The bound is δ_C≤b+1 with a leaf and ≤b+2 without leaves.

With a leaf, 2e−n≥n−2 by connectivity. For n≥11, 9(n−2)+18b≥30(b+1) for all b≤4. Without a leaf, 2e−n=n+b and for n≥11, 9(n+b)+18b≥30(b+2). Thus only n≤10 needs a finite check. The standard-library probe in branch_probe.py lists all connected simple graphs of maximum degree three with at most four branch vertices through n=10. It adds a leaf, attaches a new vertex to two vertices, or subdivides an edge, with K4 as the only all-cubic component. Completeness follows by inverting these operations at a vertex of degree ≤2, suppressing a degree-two vertex if its neighbors are nonadjacent and deleting it otherwise. This preserves connectivity and never increases the branch count. Canonicalization uses equitable refinement followed by exhaustive individualization.

For each graph the probe computes the largest induced vertex set with exactly one perfect matching. Its weighted principal minor is invertible: in characteristic two the determinant equals the sum of squared weights of perfect matchings because the permutations containing longer cycles cancel in reverse pairs. The only graphs whose resulting upper bound on nullity exceeds (9(2e−n)+18b)/30 are a three-edge star, a six-vertex tree with arms of lengths 1,1,3, and a seven-vertex tree with two branch vertices linked through a bivalent vertex. Each has two leaves at a common neighbor. Whenever both leaf edges are selected, the sum of the two leaf basis vectors is in the binary adjacency kernel and has support on active vertices. At least four characters select both nonzero tags, giving B_C≥4, impossible with b_C≥1. Every other branch component meets the required bound without using L_C or B_C.

Summing the component inequalities gives 30δ ≤ 9(2·39−43)+4L+18·4 = 387+4L, which contradicts the projection lower bound. This checks one frontier group. The Lean helpers isolate exact slots and scalar implications, with matrix-rank and graph-certificate interfaces remaining for kernel integration.
