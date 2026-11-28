# Common operand map on the exact slots

For each nonzero selector let A be the actual parity adjacency on active
directions, X the physical map on those directions, and Ω = X A Xᵀ
the invertible target. Its right section gives the image projector
P = A Xᵀ Ω⁻¹ X. If A has rank 32, P fixes the whole image of A.
For a failed physical leaf i, with its unique selected partner j,
(P eᵢ)ᵢ is the failed inverse pairing, hence zero. The i-th row of I+P
therefore supplies a left-null vector with coordinate i equal to one.
Symmetry gives a right-null vector.

Restrict each witness to the raw connected component of its failed leaf.
Selected adjacency support stays inside raw components, even after
parallel slots cancel. Distinct components meeting the failed leaves give
disjoint kernel witnesses with separate pivots. A rank-m image section
together with these pivots injects m+k bits into the n active coordinates,
where k is the number of components meeting the failed leaves. Those
components have at most 2k plus their total selected excess degree many
leaves. The implementation groups by the reachability quotient and
charges the branches of disjoint groups by a sum over the exact raw slots.

At a star of d slots, selector degree q contributes
2*[q>0]+max(q-2,0) = q+[q=1]. Across selectors the q term is at most
8d. Every selector of exactly one slot also hits the XOR of all the
slot tags, so at most eight selectors contribute the indicator.
Summing the local failure bounds gives 960+2L ≤ 8D+16P, using the
same physical inverse functional to lower-bound failures by 2L.
The endpoint count gives 2D≤2P+L+Z and the ordinary visibility budget
gives 480+8Z≤4D+8P. These three checked inequalities contradict the
six covered profiles whenever all fifteen adjacency ranks are 32.

For the native full-image check, on im A_f define B_f(A_f u,v)=uᵀv.
The section splits off the physical 32-dimensional form, so the
difference of B_f from the pulled-back Ω_f⁻¹ has rank at most
rank(A_f)-32. On a triple whose inverse field elements sum to zero,
the pulled-back forms cancel on the entire common image. The binary
rank of the sum there is therefore at most the sum of rank surpluses.
The replay constructs an intersection basis by tracked elimination; its
witness preimages are independently checked against the original columns.
