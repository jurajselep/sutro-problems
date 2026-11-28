# Exterior rank at an unopened-input cut

Work over the binary field. Let (U) have basis the input coordinates never read by the cut, let (V) index the 32 inputs, and let (O) index the 16 outputs. Contract the off-diagonal output quadratics on one input index restricted to (U). The resulting tensor (T) has factors (U,V,O). A product with operands (a,b) and output tag (t) contributes
[
(a|_U)otimes botimes t+(b|_U)otimes aotimes t .
]
Earlier products have zero restrictions. The tag is the vector of output coefficients obtained by backward propagation through addition, subtraction and copy, stopping at product results.

For (d=dim U>0) and (0le p<d), define
[
K_p(T): V^*otimesLambda^p Ulongrightarrow OotimesLambda^{p+1}U
]
by sending (fotimes x) to (f(b)totimes (awedge x)) for the simple tensor (aotimes botimes t), and extending linearly. A simple tensor has image dimension at most (inom{d-1}{p}). For (a
e0), extend (a) to a basis of (U) and use the (inom{d-1}{p}) exterior basis vectors that omit (a).

A product contributes at most the rank of ((a|_U,b|_U)) times this divisor. If the two nonzero restrictions coincide, merge the simple tensors by adding the partner factors. If (S) suffix products touch (U) and (D) have independent restrictions, rank subadditivity gives
[
S+D ge leftlceilrac{operatorname{rank} K_p(T)}{inom{d-1}{p}}ightceil .
]
At (p=0) this is the ordinary partner-input flattening. Switching (V) and (O) gives the dual orientation, with degree (d-1-p) under complementary exterior coordinates.

At (p=1), a nonzero pivot coordinate of (a) gives an explicit column dependency: the pivot column is the sum of the other wedge columns selected by (a). The Lean module uses this dependency to cap each simple tensor's generator list at (d-1) and converts an identity minor of column combinations into the stated incidence bound. Its input is a tagged product list and an equality between the target and that list's exterior columns.
