# Copy projection for an inner-index shear

For output `C[i,j]` in the rectangle, the two replacements introduce
`-A[i,p]*B[q,j]` and `+A[i,p]*B[q,j]` respectively. Their sum is the
original two-term contraction, even when the terms meet only at the root of
the existing output tree. Each preparation reads two pure input replicas.
The cached Lean check in `ShearIdentity.lean` verifies the integer identity.

For any physical placement of this construction, convert every
`sub d, b_p, b_q` preparation into `copy d, b_p` and every
`add d, a_q, a_p` preparation into `copy d, a_q`. Induct along the
instruction order. Each original input replica still holds the same input
at each read. Each converted preparation holds the original operand that
it replaces, and every multiplication reverts to its classical term.
The original reduction graph therefore still computes all sixteen outputs.
This argument also permits copies of a prepared value used only in its
designated operand role.

All destinations, write times, and retained read addresses are identical.
The decrease in physical cost is exactly the sum of the tier costs of the
dropped second reads. Dead-code elimination and exact recoloring can only
further decrease the cost. Thus, if a member of this shear family were to
beat 665, a classical program with the same arithmetic order would beat
that member on read cost. The argument relies on a selectable original
operand in every prepared value and on one transformed multiplication per
original term. It gives no bound on rewrites that combine or eliminate
multiple original product gates.

## Opposite pivots

For a fixed column, let one selected row use
`A[i,p]*(B[p,j]+B[q,j]) + (A[i,q]-A[i,p])*B[q,j]`.
Let another row use its p/q reversal, where the same sum is read unchanged.
The two consumers of that sum need different original values under the
copy projection. Replacing the common addition by a single copy and
projecting the differences leaves one of those consumers with the wrong
classical term. The measured control instead splits the shared sum into
two pure copies, each created at the first use of its own direction.
The A-sharing construction follows by transposing the roles of A and B.
