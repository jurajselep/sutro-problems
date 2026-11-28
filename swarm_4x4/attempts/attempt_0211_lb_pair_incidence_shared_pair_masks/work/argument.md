# Common operand map at rank 32

Write A_f for the binary adjacency after XORing selected slots with the same endpoint pair. Let X be the same matrix of physical operand directions for all f, and let Ω_f = X A_f Xᵀ be the prescribed 32 by 32 form. At rank A_f = 32, X maps im A_f isomorphically onto the output space. The map P_f = A_f Xᵀ Ω_f⁻¹ X has image in im A_f and satisfies X P_f = X, so P_f fixes im A_f.

For any u and v in im A_f, write u = A_f a, v = A_f b. Then
uᵀ Xᵀ Ω_f⁻¹ X v = aᵀ A_f Xᵀ Ω_f⁻¹ X v = aᵀ v.
This is independent of the lifts a and b. The compressed inverse is linear in 1/f in the companion-field coordinates, so the same four alternating forms on the physical coordinate space represent Xᵀ Ω_f⁻¹ X for all f. Consequently each pair from a basis of im A_f gives a simultaneous GF(2) equation in four sets of unordered-pair coefficients. The consistency check is necessary, and may admit solutions to those linear equations which are not pullbacks along any X.

## Counting failures uniformly over graphs

A physical leaf i whose edge tag is selected has a single adjacency neighbour j. If its coordinate vector e_i is in im A_f, the i-th coordinate of P_f e_i = e_i forces the inverse pairing of directions i and j to equal one. In particular, every such leaf in a nonsingular active connected component succeeds. On any singular active connected component of n vertices and e edges, the number of physical leaves is at most the number of selected graph leaves. By the handshake identity and e≥n−1, that number is at most two plus the sum of positive degree excesses over two. Charging two to each component's positive nullity therefore bounds the total by twice active nullity plus branch excess. This works with cancelled parallel slots since the active graph uses the XOR adjacency and a selected physical leaf cannot be cancelled.

For the degree-two, 36-product, 50-direction archived family there are 28 physical leaves and 22 bivalent vertices. If z physical leaves have restricted tag zero, the total active support is at most 8(28−z)+12·22=488−8z. Rank 32 in all fifteen characters implies z≤1 and aggregate active nullity at most 8−8z. The uniform failure capacity is at most 16−16z, but the common inverse functional requires at least 2(28−z). The argument needs no assumption about matching the endpoints and also covers repeated pairs and other non-maximal visibility.

## Cap-448 refinement allowing higher ranks

The checked attempt-203 profile reduction uses the exact same endpoints and tags for all characters. A major character has at least 34 raw active directions and a near character has exactly 33. Let N be the number of physical nonleaves, B the total excess degree above two and F the count of failed physical leaves across the near characters.

With exactly two major characters, the existing finite catalogue supplies seven nonzero cut characters that annihilate every leaf tag whose inverse functional can place all failures inside the major pair. Every single tag is visible on at most four cut characters. A bivalent star with tags t and u sees at most six, because its doubled union indicator equals the sum of the indicators of t, u, and t XOR u. This cap does not assume distinct or nonzero tags. A branching star sees at most seven and spends at least one unit of B. Any nonzero physical leaf visible on the cut is incompatible with the major pair and consumes at least one actual near failure, since saturated characters have no failures. Such a leaf still contributes at most four. Thus rank demand forces 224≤6N+B+4F. The earlier cut used 7N+4F.

The 45-profile reduction and the actual near-failure count imply 37 checked profiles under this new cut. The two complete eliminated families are (P,D,c)=(39,43,0) and (38,47,1). This result allows arbitrary adjacency ranks and any slot realizations allowed by the physical graph extraction.
