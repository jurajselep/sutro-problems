# Truncated field-product blocks

Let (A_t) be the binary tagged adjacency at character (t), and let
(T_t=M A_t M^{\mathsf T}) be its physical compression on the 32 input
coordinates. Here (M) has one column per physical operand direction.
The companion pencil is indexed by (F=\mathbb F_2[x]/(x^4+x+1)).
If (S_t) denotes multiplication by (t) on (F), then the off-diagonal
blocks of (T_t) are four copies of (S_t) and their transposes, up to
fixed reindexing. In particular, (T_{ab}=T_a T_1^{-1} T_b), since the
multiplication matrices commute.

Put (u=(1,x,x^2)), fix a nonzero (s\in F), and let (B) have
blocks (A_{su_i u_j}). Its compression by three copies of (M) has
blocks (T_{su_i u_j}=T_{u_i}T_1^{-1}T_{su_j}), so the compressed rank
is 32. The upper bound comes from factoring through 32 coordinates.
The first diagonal block (T_s) gives the matching lower bound. It
also forces (M) to have rank 32. All pairs of triples of independent
field elements reduce to this test by binary basis changes and
rescaling. Indeed the 15 three-dimensional subspaces are the 15
multiplicative translates of the fixed hyperplane. A nonidentity field
scalar preserving the hyperplane would make it a vector space over a
proper extension of GF(2) of degree 2 or 4, neither of which divides 3.

Write (D) for the number of graph directions, (U=\mathrm{im}(M^{\mathsf T})),
and (W=U^3). The bilinear form (B) is symmetric because field
multiplication commutes and each adjacency is symmetric. Over the
ambient space (V=(\mathbb F_2^D)^3), put (R=\ker B) and
(\delta=\dim R-\dim(R\cap W)). Passing to (V/R) leaves the rank of
(B) unchanged and maps (W) onto ((W+R)/R) of codimension
(3(D-32)-\delta). Restricting a form to a subspace of codimension
(c) removes at most (c) rows and (c) columns in a basis adapted
to that subspace. Thus
\[
\mathrm{rank}(B)\le 32+6(D-32)-2\delta.
\]
For any coordinate projection (\pi_i), the induced map
(R/(R\cap W)\to (\pi_i R+U)/U) is onto. Hence
(\delta\ge\max(0,\max_i\dim(\pi_i R)-32)).

The target-aligned cycle spread has (D=40), block rank 80 and
radical projection rank 40 on every coordinate at (s=1). The
refined rank ceiling is 64. This is a relaxed control, outside the
archived cap-448 profiles. The independent split-spread control has
(D=41), every binary selector rank at least 32 and spectral rank 26
at the scalar ceiling. Its rank 92 exceeds even the unrefined block
ceiling 86.

## Relation to scalar specialization

The full (4\times4) block matrix uses both full power bases. For any
edge tag, its associated nonzero functional is uniquely
(z\mapsto\mathrm{Tr}(\gamma z)) for a field (gamma).
Thus the full block matrix represents the trace pairing of a single
weighted adjacency over (F). Its binary rank is four times that
weighted adjacency's field rank. Truncating both sides to hyperplanes
and retaining the three coordinate projections of the resulting
radical gives additional data.
