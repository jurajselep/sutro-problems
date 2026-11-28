# Cancellation-aware four-cell component Hall matching

Let P count exact nonzero-wedge product events, D count their distinct binary
operand directions, N count quadratic-zero nonmultiplication reads, M count
quadratic-zero multiplication reads above address 4, d be the cancellation
read charge, and C count original basis directions absent from all
quadratic-zero ADD/SUB read slots. Let R count ADD/SUB instructions with at
least one quadratic-zero source. Write A for their number of quadratic-zero
read slots and B for the number of mixed instructions; 2R = A+B and
A >= 32-C.

## Matching the four-cell supplies and reserving read tokens

Allocate four initial cheap tokens, one for each quadratic-zero
multiplication read above 4, one for each quadratic-zero nonmultiplication
read, and one for each above-address-one quadratic source counted by d.
Use one left vertex per distinct exact-operand direction, realized by a
representative actual exact operand use. A slow representative matches its
read slot. For a cheap representative match its direction's first cheap
appearance, which is initial or supplied by a COPY from outside the four
cells, an ADD/SUB of two pure sources, or a cancellation of two quadratic
sources. Each event supplies at most one direction. A useful cancellation
has different source addresses, since both linear parts cancel if the
addresses coincide, so it can use one of its own cancellation read tokens.
A product always writes a zero linear part.

Reserve one more left vertex for every ADD/SUB with at least one pure
(quadratic-zero) source. For a mixed instruction reserve its only pure read:
a mixed result has a nonzero quadratic part and cannot be a first arrival.
For a two-pure instruction reserve the other read, leaving a read available
for its first-arrival supply. These matches are disjoint. With S = 4+M+N+d
this proves D+R <= S. If B=0, every quadratic-nonzero value has linear part
zero by induction, so the same matching omits the d tokens. Projecting away
event identities and dropping reserves beyond ceil((32-C)/2) gives the first
graph in component_probe.py. If 2(S-D) = 32-C_upper, then B=0 even when d
was included, since 2R=A+B and A >= 32-C >= 32-C_upper.

## Connecting mixed components with one auxiliary vertex

Start with the 32 singleton input coordinates and an isolated auxiliary
vertex *. For every two-pure-source ADD/SUB with two nonzero linear parts,
join the current components of their supports when these are different.
For every mixed ADD/SUB with nonzero pure linear part, join the source
component to *. Ignore redundant joins and count only joins of two
components that each contain an input coordinate as coordinate merges.

Inductively, every nonzero pure direction has support in one current
component, and every quadratic-nonzero value has linear support in the
current component of *. Initially this holds because inputs are basis
vectors. COPY propagates the property. MUL has zero linear part. A sum of
two pure sources stays inside their joined component. A mixed sum joins
the new support to *. A sum of two quadratic sources stays inside * even
if its quadratic part cancels. Thus cancellation never needs its own
component merge, regardless of the cancellation charge or number of mixed
writes. This is the change from attempt 0362, which required d=0 or a
restricted one-mixed-source case for its occurrence graph.

Let a be the number of coordinate merges and t the number of final
singleton components touched by a pure ADD/SUB read. There are 32-a
coordinate components. Charge each merge to its ADD/SUB reserve and each
touched singleton to the reserve of its first touch. A singleton touch
cannot share a coordinate merge: in a two-pure instruction the singleton
would join the other source's component, and in a mixed instruction a
coordinate merge likewise incorporates the singleton. Two distinct final
singleton touches cannot share an instruction because their supports
would be joined. The first mixed instruction can attach a singleton to *
without consuming a coordinate merge, so a first touch at that event is
legitimate. Consequently a+t <= R <= S-D.

## Matching the exact operand occurrences

Every untouched singleton needs at least four exact operand read slots
in its component by the rank-four coordinate contraction. For any larger
component pick distinct coordinates u and v in it. Each of the
functionals u, v and u+v requires at least four incident exact product
events because its contraction of the target output space has rank at
least four. An incident event contributes at least one qualifying slot,
and each slot qualifies for at most two of the three functionals.
Therefore at least six distinct slots belong to the component. The
contraction facts are those in attempt 0298's kernel-checked ComponentHall
module. Slots for different components are disjoint because of the
invariant. Match four or six distinct slots accordingly and waive all
demands for touched singletons. With at most C untouched singleton
components, this matching has at least 6(32-a-t)-2C demands. Enlarging
all neighborhoods to the full 2P physical slots, then dropping demands
down to max(0, 6(32-(S-D))-2C_upper), preserves the matching. A deficit
therefore excludes every trace with the specified counters and D.
The arithmetic enumeration that would show it covers every trace of
cost 448 remains a separate step.

## Saved chronology quotient matching

For each exact multiplication event, form all pairs co-resident in the
saved linear history at its stage with its fixed slow-port count. Retiming
relaxes that stage to any saved state. For a single missing cancellation
mask u, each operand is a+alpha*u, with alpha binary. Its pair wedge is
a∧b + u∧(alpha*b+beta*a); add the fixed term and the 32 basis-coordinate
wedges with its partner. Each actual wedge is thus in the event's option
span simultaneously for all u. This relaxation permits extra independent
cancellation directions at different events.

Project modulo the spans of all events at or below the port cutoff.
Choose independent dual rows whose evaluations on the sixteen targets
have full row rank. Join a dual row to an event above the cutoff if the
row does not annihilate its option span. In any valid trace represented
by the history, evaluations of its actual exact wedges span the target
images. The projected event matrix thus has full row rank and a
nonsingular square submatrix with distinct event columns. The determinant
expansion has a nonzero permutation term, giving a matching in the
relaxed graph. This is a trace-to-matching implication for histories
that contain all actual simultaneous pure pair options. In particular,
the calculation permits stale linear values across unmodeled quadratic
overwrites. The provided skeletons are not proved exhaustive.
