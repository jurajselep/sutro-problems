# Principal Pfaffian identity

Let (R=mathbb F_2[x_0,x_1,x_2,x_3]). Use one tagged operand graph for the four basis characters, with generic alternating adjacency (A(x)). A tag (t) denotes the weight (sum_i t_i x_i). Parallel edges combine by XOR. Let (X) have the 32-bit operand direction at each vertex as its column. The four basis identities give the polynomial equality (Omega(x)=X A(x) X^mathsf T).

The order-32 Pfaffian of this compression is
[
operatorname{Pf}(Omega(x))
 = sum_{substack{Ssubseteq V\|S|=32}}
   det X_{:,S},operatorname{Pf}(A(x)_{S,S}).
]
Apply Cauchy–Binet twice to the determinant of the compression. The summand for column set \(S\) and row set \(T\) is \(\det(X_{:,S})\det(A_{S,T})\det(X_{:,T})\). Since the adjacency is symmetric in characteristic two, the \(S\ne T\) summands cancel in transposed pairs. For \(S=T\), the principal alternating determinant is the square of its Pfaffian. Thus the determinant identity is the square of the displayed identity. The polynomial ring is a domain, so Frobenius is injective and the Pfaffian identity follows. For the target, ordering coordinates by the contracted matrix index gives four identical off-diagonal alternating blocks with biadjacency (M(x)). Block factorization and the determinant expansion give (operatorname{Pf}(Omega(x))=det(M(x))^4).

The probe relaxes the fixed maximal minors (det X_{:,S}) to arbitrary binary coefficients and computes exactly the resulting span. In a disjoint component decomposition, the principal Pfaffian factors, with an odd-sized restriction contributing zero. Taking independent local span bases before each multiplication preserves the global span by bilinearity. There are (inom{19}{3}=969) degree-16 monomials. A saved separator is a list of their packed exponents. The parity of the selected coefficients is zero on every basis vector and one on the target.

## Independent check of the 38-product obstruction

The 11 selected exponents decode to (x_0^a x_1^{16-a}) for (aequiv0,2pmod3). This is the coefficient of (1) in evaluation at ((omega,1,0,0)) over (mathbb F_4) with (omega^2=omega+1). The graph ranks 30 and the output ranks 32. The Lean replay computes matching terms in each component with multiplication modulo (omega^2+omega+1) and XOR of all terms sharing an endpoint mask. The sum of the largest local degrees with a nonzero coefficient is 15. Every order-32 principal Pfaffian therefore evaluates to zero. The target block evaluates to a nonzero field element. The transfer from physical programs to symbolic Pfaffians and the exact 931-dimensional span calculation remain outside Lean.

The old leaf-free spread also has a pointwise GF(4) obstruction. Assigning its five planes to the annihilators of the five lines on which the target has rank 16 produces a control that passes every GF(4) line and the symbolic span test. Thus neither full-scale rejection demonstrates an advantage over pointwise extension-field rank on these controls.

## Why the symbolic condition can be strictly stronger

For the four-vertex path with consecutive weights (x,y,x), the sole order-four Pfaffian is (x^2). With weights (x,y,y), it is (xy). At (x=0) the two alternating matrices have identical rank. At (x
e0) the first has full rank, so the first graph dominates the second in pointwise rank over every extension. Yet (xy) is outside the binary span of (x^2). The Lean audit checks the coefficient values at ((1,0)) and ((1,1)) that rule out any scalar multiple. This example uses a small pencil separate from the matrix-multiplication frontier.

## Replay

From the attempt directory, run `python3 work/pfaffian_probe.py`, `PYTHONDONTWRITEBYTECODE=1 python3 work/line_probe.py`, `PYTHONDONTWRITEBYTECODE=1 python3 work/spread_probe.py`, and `bash work/check_pfaffian.sh`.
