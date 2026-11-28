# Square coefficients in the tier quotient

Over the binary field, write a product of linear forms as `(w, s)`, where
`w[i,j] = u[i]v[j] + u[j]v[i]` for `i < j`, and `s[i] = u[i]v[i]`.
The sixteen target polynomials have `s = 0`. Projection onto `w` gives the
exterior test of attempt 273.

For a chosen union of tier classes, let S be the span of all allowed products
in those classes and let T be the span of the sixteen targets. Every successful
choice of actual products with m events outside that union satisfies
`dim((T + S)/S) ≤ m`. The reason is that each outside product supplies at
most one dimension. Giving each included class the span of its entire pool
relaxes the requirement that it use only its recorded number of events.

Write W for the image of S under exterior projection and D for the subspace
of pure squares in S. If S' is the subspace of exterior vectors lifted by
square-free vectors of S, its codimension in W is
`dim(W) + dim(projectSquares(S)) - dim(S)`. It bounds the gain the
diagonal can produce for any targets, even when the relabeling is unknown.

A product with nonzero square part and zero exterior part must have equal
operand parity vectors. Indeed, choose x at which both operands are one.
The zero exterior coefficient at (x,y) then forces equality at every y.
The Lean module verifies this classification from checked multiplication.
The supplement tests arbitrary extra square-only events using directions
present in any saved state, irrespective of their cost or timing. Adding k
such vectors can reduce a quotient rank by at most k, and can never reduce
it below the exterior quotient rank. The enumeration is per cut and hence
allows different square choices for different cuts.

In the nine-event cut of anchor 168 at the quotient-search relabeling, the
exterior rank is 11. The augmented rank is 12 even after granting any one
square-only event from the saved states. Some choice of two can reduce it
to 11. The separate Hall relabeling of anchor 168, identified by attempt
273's dual certificate, has no improvement from the lift. Anchor 176's
perfect-Hall relabeling has ranks 13 exterior and 15 augmented when all
tier classes are included. One arbitrary extra square can remove at most
one dimension, and two square choices from its saved states erase the gain.
Neither finite calculation quantifies over linear skeletons.
