# Projection at the surviving 36-product count

Let (G) be the symmetric adjacency of the weighted operand graph over GF(16). The weight of each slot is the contraction of its full binary tag against (M=C^3+alpha C^2+alpha^2 C+(alpha^3+1)I). Slots with the same unordered pair add their weights. If (U) lists the distinct directions as columns, the exact tagged expansion is (UGU^mathsf{T}=Omega(M)).

The matrix (M) is the outer product of ((9,4,2,1)) and ((1,2,4,8)) in the polynomial-basis encoding. The matrix-multiplication tensor has four disjoint inner-index blocks. Each has two off-diagonal rank-one blocks acting on separate variable sets, so its rank is eight.

For any nonzero binary character of the companion pencil, let (J) be the inactive vertices and (A) its complement. The active columns span all 32 coordinates over GF(2) because the corresponding binary pencil target is invertible. An invertible 32-column minor stays invertible over the extension. Hence the kernel on the active coordinates has dimension (k=|A|-32). This permits excess active vertices.

Write (j=operatorname{rank}(pi_JG)), (L=|J|-j), and (K=ker Ucapoperatorname{im}G). Restricting the inactive projection to (K) gives an image of dimension at most (j) and a kernel of dimension at most (k). Thus (dim Kle j+k). On (G), left multiplication by (U) loses (dim K). The resulting rank equals (operatorname{rank}(GU^mathsf{T})) by symmetry and transpose invariance. Since (operatorname{im}(GU^mathsf{T})subseteqoperatorname{im}G), the final multiplication loses at most (dim K) again. Thus (operatorname{rank}Gle8+2(j+k)).

The frequent-surplus scan at cap 447 gives ten (c=0,P=36) rows with lower and upper direction covers both equal to 50. Thus (j+k=18-L), so (operatorname{rank}Gle44-2L) and the weighted graph defect is at least (6+2L) for each character. In particular, this rules out a nonsingular weighted adjacency for any of these rows. This inequality is a prerequisite on the graph of each row. A numerical exclusion of the entire count still needs a uniform upper bound on defect.
