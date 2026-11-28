# Closed-output equivalence

The archive reader checks that each classical product is built exactly once.
At a live cut, positive quadratic tokens for an output have disjoint supports
whose union is the built part of that output. Each token is read once, by an
addition in its own output or at exit. Input replicas retain their variable
labels and tiers across every cut.

After an output's fourth product, no suffix multiplication can write a
term to its reduction. Its entire remaining reduction consumes just its live
tokens. Two cuts with the same built mask can therefore biject their closed
outputs by matching the multiset of token tiers of each complete group.
Within the matched groups, the tier-preserving token bijection can disregard
their particular partition of terms. No suffix may combine two groups.
Any composition of these correspondences preserves the invariant and
determines a permutation of the completed output identities. The physical
replay transports that permutation and restores row-major output addresses.

Matching live cells within a tier extends to a bijection of all addresses
of that tier. Applying this bijection to a donor instruction preserves its
read cost and gives its write the same overwrite freedom as on the donor.
The labeled and closed-output graph distances thus price complete executions,
including final reads. The positions of the archived reads are held fixed
when taking distances.

For a paid ADD, teaching the quotient one new edge can remove exactly two
tokens in one output and insert one token into that output. The new live
tier count must fit after freeing the two operands. All built bits and all
linear replica tiers are invariant. The one-edge screen can use one
representative per source class, since a closed-group relabel transports any
legal pair and its charge to the representative. Every admissible target
must belong to the suffix bucket with the same built bits and linear
replicas and one fewer live token. The bucket minimum is a lower bound on
its suffix charge. Screening at a specified cap therefore preserves every
eligible one-edge match at that cap.
