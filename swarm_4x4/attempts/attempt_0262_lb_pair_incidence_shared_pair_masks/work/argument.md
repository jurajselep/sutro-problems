# Excluding the surviving 38-product, 46-direction family

Attempt 219's cap-448 frontier has one row with `(P,D,frequent)=(38,46,0)`. The argument below excludes every realization of its product and direction counts by a common operand map, independently of the read counts and of the precise higher adjacency ranks. Attempt 252 forced zero active nullity at `(37,48)`. Here a positive-nullity case remains, and the new step uses the parity of each component's active support to confine the entire nullity to a single character on a single component.

Attempts 149 and 153 supplied 36-product, 50-direction rank-only controls. Attempt 211 already generalized their exclusion within that archived rank-32 family. This attempt targets the surviving 38-product row and permits ranks above 32. The new rank-only control has four such characters and is retained in work/fresh_rank_only_counterexample.json.

## Common images and the two units of slack

Use one list of tagged operands from the output expansions restricted to the four-dimensional companion-field pencil. The common direction matrix X gives Ω_f = X A_f Xᵀ for each nonzero binary character f, where A_f is the selected adjacency with parallel edges XORed. The exact products are nonzero wedges, so their endpoints are distinct and nonzero. A zero tag can be deleted, and two parallel products can be merged with the XOR of their tags. Each would give a list of 37 slots covered by the original 46 directions with the same pencil expansions, violating strict tagged incidence 120 < 46+2·37. Thus the graph is simple and all tags are nonzero. All 46 counted directions occur.

Write a_f for the number of active vertices and r_f for the rank of A_f. Each r_f is even and at least 32. Define J = Σ_f(a_f−r_f), H = #{f : r_f ≥ 34}, B = Σ_v max(0,degree(v)−2), and F as the total count of failed physical-leaf inverse pairings in rank-32 characters. The 76 endpoints give 16+B leaves and 30−B nonleaves. Local visibility ceilings are 8, 12, 14, and 15 for degree 1, 2, 3, and at least 4, respectively. This follows by taking the complement of the annihilator of all incident tags. Hence Σ_f a_f + 2B ≤ 4·46+8·38 = 488, giving J+2H+2B≤8.

When r_f=32, X maps im A_f isomorphically onto the 32-dimensional target because Ω_f is invertible. The endomorphism A_f Xᵀ Ω_f⁻¹ X is consequently the identity on im A_f. For an active physical leaf i with unique neighbor j, if e_i is in im A_f, its i-th coordinate gives X_jᵀ Ω_f⁻¹ X_i=1. In particular a failed leaf is in a singular active component. A connected component has at most two leaves plus its excess degree above two, by the handshake identity. The number of singular components is at most a_f−r_f. These observations give F≤(2+B)J. Each fixed physical operand pair has a single four-bit inverse functional (InversePairingCharacter.pairing_as_character), with at least two failures among the characters selecting the leaf tag. Thus (16+B)·max(0,2−H)≤F.

If H=2, MajorLeafCuts.two_cut provides seven characters annihilating all leaf tags whose failures lie entirely in the major pair. Each tag sees at most four of those characters. A degree-two vertex sees at most six by the doubled-union identity for its two tags and their XOR. Branching can spend one additional unit per vertex, bounded by B. Any visible leaf has at least one failure outside the major set and contributes at most four to the cut. Thus 224≤6(30−B)+B+4F. If H=3, MajorLeafCuts.three_cut gives one annihilator, so 32≤30−B+F. The complete arithmetic in SharedRankSlack.rank_slack gives B=0 and either H=4, J=0 or H=3, 1≤J≤2. Since Σ a_f≥480+2H≥486, a repeated incident tag at a degree-two vertex is impossible. It would lose four from the 488 ceiling.

## Componentwise support parity

In any component of the physical graph, the parity of its number of active vertices is a square-free polynomial of degree at most two in the four character bits. Each vertex contributes a linear tag test or the OR of two linear tests, and OR is x+y+xy in GF(2). A nonzero such polynomial has weight at least four across the sixteen inputs. SharedRankSlack.support_even_of_few checks this on all 1024 zero-constant codes and proves closure under the vertex sums. The zero character has empty active support.

For each physical component C and each f, write j_(f,C) for the active nullity there, so Σ_(f,C) j_(f,C)=J. The component adjacency is alternating and has even rank. Therefore odd active support requires j_(f,C)≥1. Since J≤2, each component's active support has even size on every character by the quadratic weight bound. All positive j_(f,C) are even, so there is at most one pair (f,C) with positive nullity. Its nullity must be two.

## Weighted rank bound for the same direction map

The physical graph is a disjoint union of paths and cycles, with exactly D−P=8 paths. No triangle occurs: the two distinct tags at any vertex are both selected on four characters, each of which leaves a two-edge path or the full triangle, both singular. For a path on which every character's active adjacency is nonsingular, every active run has odd edge length. To see that the full path has odd edge length, write its first tags as a,b,c. There is a character selecting a and b, so a two-edge path is impossible. If c differs from a and b, some character selects a and b while leaving c dark: for c=a+b it follows from linearity, and otherwise the three tags are independent. This makes an even first run. Thus c=a. For any character selecting a, removing the first two slots either removes an isolated edge and its dark separator or shortens the first run by two, preserving odd runs in the tail. Induction gives odd full length. This is also the induction kernel-checked in attempt 103 as ParitySupport.path_tail_even. Therefore any even-edge path occupies the unique exceptional pair's component.

Over GF(16), take the projector onto the α eigenline of the companion matrix C, where α is a root of x⁴+x+1. The projector is proportional to C³+α C²+α² C+(α³+1)I, obtained by dividing the characteristic polynomial by x+α and normalizing at α. Its four coefficients form a binary basis up to common nonzero scale, so every nonzero edge tag receives nonzero weight. The resulting physical weighted adjacency W compresses through the same X to the corresponding target Ω of rank 8 (the block for a rank-one character matrix has rank four, and its transpose doubles it).

Write δ for the nullity of W, and L_f for the codimension of the projection of im W to the f-inactive coordinates in that coordinate space. For each f the restriction of X to its active coordinates has rank 32, since Ω_f is invertible. By projecting ker X ∩ im W to the inactive coordinates, its dimension is at most (a_f−32)+(D−a_f−L_f) = D−32−L_f. Left compression of W loses at most this much rank. By transposition the second compression loses at most the same amount, since im(W Xᵀ)⊆im W. Consequently 8≥D−δ−2(D−32−L_f). Summing over fifteen characters gives
```
30δ − 4Σ_f L_f ≥ 30(56−46) = 300.
```
Nullities and projection losses are additive across physical components.

A weighted path is nonsingular for even vertex count, by the unique perfect matching, and has nullity one for odd vertex count, by its even principal subpath and the parity of alternating rank. The possibly exceptional even-edge path contains at least three vertices, so if E counts such paths then E≤1, and all paths contribute at most 30E to 30δ−4Σ L. They consume at least 16+E vertices.

A weighted cycle of even (odd) order has nullity at most two (one), by an even principal subpath. Write n for its order and δ_C for its nullity. For a 4-cycle, equating selection bits on two consecutive pairs of edges imposes two binary linear equations in four bits. It leaves at least three nonzero characters. For a 6-cycle, equality on three consecutive pairs leaves at least one nonzero character. Whenever the component is nonsingular on such a character, the paired pattern must be entirely inactive, because any nonempty pattern consists of even runs or the full cycle. An entirely inactive component contributes L_(f,C)=δ_C. Thus on 4- and 6-cycles of nullity two, the usual loss floors 6 and 2 lose at most two when that cycle contains the exceptional pair. This gives
```
30δ_C − 4Σ_f L_(f,C) ≤ 9n + 8·I(C contains the exceptional pair).
```
It also holds for all other cycles directly by their order and nullity. Since E even-edge paths have already used E exceptional pairs, the cycle exception indicators sum to at most 1−E. The upper bound becomes
```
9(46−16−E) + 30E + 8(1−E) = 278+13E ≤291,
```
contradicting 300. This allows all rank profiles, including the H=3 one that remains after the scalar sieve.

## Verification boundary

SharedRankSlack.lean checks the exact-slot simplification and program extraction, the inverse pairing and the leaf condition on a coded adjacency image, the scalar sieve, the quadratic parity certificate, uniqueness of the positive nullity entry, and the component and final numeric inequalities. The graph component decomposition, rank-to-image-code implication, rank and failure counts over components, and GF(16) projection argument are mathematical steps. The Lean universal cost theorem still certifies 448.
