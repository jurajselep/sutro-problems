# Rank-one coefficients and the exact product list

Let `w[e] = u[e] ∧ v[e]` be the ordered list from `collectEssMulWedgesExact`. The theorem `ExactProducts.spans_outputs` supplies binary masks `t[e,i,j]` such that `c[i,j] = Σ_e t[e,i,j] w[e]`. Choose one witness per output. Over any characteristic-two field K, set `z[e] = Σ_(i,j) M[i,j] t[e,i,j]`. Exchanging the two finite sums gives

`Σ_e z[e] w[e] = Σ_(i,j) M[i,j] c[i,j]`.

Repeated products remain separate summands. The equality holds for every valid trace and every choice of binary witnesses. The Lean specialization theorem uses two masks for the two GF(4) coefficient bits of a prescribed matrix. The argument above also gives a single system of output masks usable simultaneously for all coefficient matrices.

The target matrix is the direct sum over the four inner indices of `[[0,M],[Mᵀ,0]]` after permutation. Its image in each block is `im(M) ⊕ im(Mᵀ)` because the two input vectors vary independently. Thus the target rank is `8 rank_K(M)`. For `M = a bᵀ` with both factors nonzero, each block's image is spanned by `(a,0)` and `(0,b)`. Both generators are attained by scaling a coordinate on which the corresponding linear functional is nonzero. Normalizing the first nonzero entry of a to 1 leaves 85 left factors over GF(4). There are 255 nonzero right factors. The Python replay checks the resulting 21,675 distinct matrices entrywise and by exact elimination using the incumbent's 64 ordered products.

# Strict inequality at binary saturation

Assume `D + 2P = 120`, where D counts distinct operand directions and P counts exact products. Use the four binary combinations `I,C,C²,C³`, with C the companion matrix of `T⁴+T+1`. Any nonzero binary character selects an invertible output-coefficient matrix, hence a 32-rank alternating target by the identity above. Let the tag of an edge consist of its four binary coefficients.

Sum the numbers of active operand directions over all 15 nonzero characters. The target rank gives a lower bound of 480. A vertex of degree one is active for at most eight characters and one of degree two for at most twelve. For degree at least three, 15 is a strict improvement over `4+4d`. Counting both endpoints of every product gives the upper bound `4D+8P=480`. Equality forces every vertex to have degree one or two, with nonzero and distinct incident tags. Each character has exactly 32 active directions. The matrix U of direction columns restricted to those directions is invertible, and so is the active adjacency, because their composite gives the nonsingular target. Self-loops are excluded by the exact list's nonzero wedge test. Parallel pairs are excluded by choosing a character selecting both distinct tags, which makes their isolated adjacency zero over GF(2). An active connected path must have an even number of vertices. A fully active cycle is singular over GF(2) because the all-ones vector is in its kernel. Thus a path on three vertices or a triangle is excluded by selecting any adjacent pair.

Over GF(16), choose a root α of `T⁴+T+1` and combine the same four coefficient matrices with `(α³+1, α², α, 1)`. This coefficient vector is a binary basis, so every nonzero edge tag gets a nonzero weight. The polynomial with these coefficients is `(T⁴+T+1)/(T+α)`, which is nonzero at α and zero at the other three roots. The roots are distinct since the derivative is 1. The companion matrix has these four eigenvalues, so the specialized coefficient matrix has rank one. The matrix on input coordinates is `U G Uᵀ`, with G the weighted adjacency, and has rank eight.

Write `δ = D − rank(G)` and let B count rank-two four-cycles. For each character f, let J be its inactive vertices and set `L[f] = |J| − dim(π_J im G)`. The projection of `ker U` onto J is injective because its complement consists of 32 independent columns, a property preserved over GF(16). Then `dim(ker U ∩ im G) ≤ D−32−L[f]`. Left multiplication by U loses exactly this intersection dimension in rank. Since G is symmetric, `rank(UG) = rank(GUᵀ)`. The second multiplication therefore loses at most the same dimension, using `im(GUᵀ) ⊆ im G`. It follows that

`56 + 2 L[f] ≤ D + δ`.

An even path has full rank by expanding its determinant at an endpoint and iterating over the unique perfect matching, whose edge weights are nonzero. An odd path has defect one since an even-order principal path minor is full rank and any odd alternating matrix is singular. A cycle has defect at most two for even length and at most one for odd length, by retaining an even principal path. This bounds the defect on an n-vertex path by `(n−2)/3` and on an n-vertex cycle by `n/3`, except rank-two four-cycles, which exceed that bound by 2/3. There are `D−P` paths. Summing gives `3δ + D ≤ 2P + 2B`.

In a four-cycle consider the characters annihilating the differences of two disjoint adjacent edge pairs. Two homogeneous binary equations on four coordinates leave at least three nonzero characters. On each such character, every nonempty paired selection is a two-edge path or the full cycle, both singular. The whole cycle is inactive for all these characters. Thus each rank-two four-cycle contributes two units of L on at least three characters. Because images and projection losses add over disjoint components, `Σ_f L[f] ≥ 6B`.

Suppose `P+D ≤ 84`. Summing the projection bound gives `840 + 2 Σ_f L[f] ≤ 15(D+δ)`. The defect bound implies `15(D+δ) ≤ 10(P+D+B) ≤ 840 + 10B`. Hence `12B ≤ 2 Σ_f L[f] ≤ 10B`, so B and every L vanish, `P+D=84`, and the defect bound is tight. The only components attaining their individual bounds are two-vertex paths, five-vertex paths, and defect-two six-cycles.

- On a five-vertex path, annihilate the two differences of successive adjacent edge pairs. Any nonempty paired selection has a run of two or four edges, which is a singular active path. A nonzero character satisfying those two equations leaves the whole path inactive, contributing defect one to L.
- On a six-cycle, annihilate all three adjacent pair differences. Three homogeneous equations still admit a nonzero binary character. A nonempty paired selection gives a run of two edges, a run of four edges, or the full cycle, so the whole component is inactive and contributes defect two to L.

Since every L vanishes, all components are two-vertex paths. Then `D=2P`, and saturation gives `D=60, P=30`, contradicting `P+D=84`. Thus every saturated exact product list of a valid trace satisfies `P+D ≥ 85`.

# Cap-439 projection

The ten rows from `joint-reserve cases 439` have c=0. The incidence inequality gives `D ≥ 120−2P`. The same distinct count obeys all three upper caps from the two cover theorems already used by the incumbent cost proof. In row notation their values are `(n0+m4+36+2d)//2`, `4+m4+n1+d`, and `r9+c+n1+d−22`. The third is the paired cover at nine with the incumbent's `31 + traceMulQZero 9 ≤ c+r9`. The lower bound equals the minimum upper cap on all ten rows. This forces `(P,D)=(36,48)` four times, `(37,46)` once, and `(38,44)` five times. All have `P+D≤84`. The strict cut rules out each row of this finite projection. The graph-to-cost integration remains a Lean proof obligation.
