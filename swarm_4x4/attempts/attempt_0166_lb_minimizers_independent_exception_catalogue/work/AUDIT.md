# Finite audit of the five cost-447 endpoint profiles

The independent Python enumeration excludes all five supplied (P,D,c) triples under the capacity lemmas below. It never imports or launches the proposed Rust search. The positive control (38,46,0) leaves 920 abstract combinations. These are surviving relaxations. They do not construct a matrix multiplication program.

## Physical assumptions

- Each of P product slots contributes two physical operand endpoints. D counts the distinct operand vectors actually used. Each vertex has positive degree. At least c distinct directions occur at least four times. A loop uses two physical incidences.
- For one common exact GF(16) expansion of the product rows, selecting one nonzero character f activates at least 32 distinct endpoint vectors. Selected tags are the nonzero bits of the ordinary binary dot product. A zero-tag row can consume endpoints and remain invisible.
- For a fixed f, let X have columns for the distinct active endpoints and A be the symmetric alternating adjacency matrix over F₂ of the selected edges. The physical rank-32 character form equals X A Xᵀ. Opposite entries are added over F₂, so parallel edges cancel pairwise and a loop contributes zero. An isolated active vertex can remain in X.
- A physical leaf is incident to one edge with a distinct neighbor. When its tag is selected, its unique adjacency survives all parity cancellations. The inverse pairing uses its same fixed neighbor and endpoint for every nonzero character.
- At 32 active vertices, A and X are invertible, so the leaf inverse pairing equals 1. At 33 active vertices, rank(A) is at least 32 by compression, even by alternation, and at most 33. Thus rank(A)=32. Its graph has exactly one singular connected component by additivity of block nullity.
- Write B=A Xᵀ (X A Xᵀ)⁻¹ X. It fixes im(A) by the rank-32 compressed image identity. Every coordinate of an invertible component lies in im(A). For such a leaf, the diagonal of B reads exactly the pairing with its unique neighbor. Thus exceptional physical leaves can occur only in the one singular component. Isolated vertices contribute no physical selected leaves. A connected graph with an edge has at most 2+Σ max(deg−2,0) leaves. The selected simple degrees are bounded by the physical degrees. A selected physical leaf remains a graph leaf. This holds when a component consists of one edge.

## Counts and exception capacity

A vertex of degree k has at most 16−2^(4−min(k,4)) active characters, because at most k independent tag bits are tested. The audit partitions 2P−D without cost pruning, constructs every positive-degree profile and subsequently filters by this exact ceiling and the required c.

M records each character with at least 34 active vectors. The u other exceptional characters each have exactly 33. Their identities may be forgotten in this necessary relaxation. The remaining slack is the profile ceiling less 480+2|M|+u. Every zero-tag leaf consumes eight of these units.

For a fixed leaf endpoint and neighbor, all pairings are linear functions of the four binary bits of f⁻¹. The audit derives all field inverses from x⁴+x+1 and verifies the 15 frozen 32×32 inverse matrices entry by entry as linear combinations of the four basis matrices in that parameter. Independently multiplying every frozen primal matrix by the putative inverse gives the identity. These two checks cover arbitrary endpoints by bilinearity. Every nonzero leaf tag requires at least two bad characters for any such functional.

For each M, eligible tags can satisfy a common functional for that leaf outside M. Different leaves may choose different functionals. A leaf with an ineligible tag requires at least one exception among the size-33 characters. On the annihilator of the eligible tags, active leaves therefore require such ineligible tags. The independent check measures the maximal number of annihilator hits explicitly for each tag. This yields a necessary lower bound on the number of exceptional leaves. When u=0 and every degree is at most two, the weighted cut counts active rank demand directly over the characters seeing exactly two eligible tags. Zero leaf tags add no weight. All pairs, including coincident and zero tags, are allowed on the nonleaf side.

For a degree-four vertex at zero remaining slack, its observed visibility must achieve the ceiling 15. The four tags then span rank four, so precisely one character sees all four. Across u size-33 characters its branch contribution is at most u+1 (zero if u=0). This refinement is never used when the slack allows a dependent tag quadruple.

## Execution and limits

Run `python3 work/verify.py` and `python3 work/compression.py` from the attempt directory. The second script checks every simple five-vertex graph and every kernel choice for full-rank compression to four coordinates. Left GL(4) preserves the compressed pairing. Of 13,888 invertible compressions it verifies 69,440 instances of image fixation and observes 4,480 real singular-component leaf exceptions. The first script also checks the graph bound on 6,000 seeded multigraphs including loops and parallel edges. No test found a counterexample to the stated implications.

The physical graph dictionary, component leaf bound, degree refinements and finite contradiction still need to be connected in a clean Lean proof before raising the numerical bound. The five supplied triples presuppose the stronger tier projection with P≤38 visibility. The frozen #147 model additionally contains boundary rows with c=0,P=38. Their removal must use a corresponding physical argument or certified projection.
