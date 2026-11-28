# Four-cell Hall cuts with a mixed-source reserve

Use the trace counters in the frozen native projection. Let P count exact
product events, D count their actual distinct binary operand directions,
N count quadratic-zero nonmul reads, M count quadratic-zero mul reads
above four and d be the above-one cancellation charge. All linear and
quadratic projections here are the binary projections of the Lean model.
Let A count quadratic-zero ADD/SUB source occurrences and B count
ADD/SUBs with exactly one quadratic-zero source. Write c₀ for the number
of original basis directions absent from the quadratic-zero ADD/SUB
sources. This differs from the native row's frequent-direction counter.

## First-direction matching

Take one left node for each exact operand direction, realized by a
representative operand use. Use as right nodes the at most four initial
cheap inputs, actual slow mul operand slots, and one potential supply
per quadratic-zero nonmul read or above-one cancellation charge.
Assign a representative to its actual slow read if that read is slow.
Otherwise use the first cheap appearance of the direction up to that
read. A COPY from a cheap cell cannot make a first appearance. A COPY
from above four spends its one read. A pure ADD/SUB can make one novel
form and spends two pure reads. A cancellation with a nonzero linear
result needs distinct source addresses, so spends at least one
above-one quadratic cancellation token. An exact nonzero product
operand is quadratic-zero with nonzero linear part. Products always
write zero linear part. Different directions cannot choose the same
first-appearance event or the same slow operand occurrence.

Reserve one extra left node for each ADD/SUB that reads any
quadratic-zero source. If it reads two, match this node to the second
read token. If it reads one, its result has nonzero quadratic part and
it supplies no cheap operand direction, so match the node to its only
pure read. These matches use disjoint physical tokens. The number of
reserve nodes is (A+B)/2, so
`2D+A+B ≤ 2(4+M+N+d)`. The relaxed graph forgets the event identity
and keeps at least `ceil((32-c₀)/2)` reserve demands since
`32-c₀ ≤ A`. It uses all 4+M+N+d tokens as the representative
neighborhood and the N+d trailing tokens as the reserve neighborhood.

If B=0, induction on the trace shows every quadratic-nonzero cell has
zero linear part. It is true initially and preserved by COPY, MUL,
two pure sources, and two quadratic sources. With no mixed ADD/SUB,
cancellation cannot introduce a nonzero linear value, so all d right
nodes can be dropped. Lean's HallInjection.program_budget checks both
forms of the supply bound and the two bounds on c₀ from the same exact
operand count, including the stronger bound when P≤38.

## Component matching for the remaining rows

These rows have d=0 except row 350. When d=0, cancellation supplies no
nonzero direction, since a nonzero cancellation would use distinct
addresses and pay at least one unit. Thus every nonzero quadratic-zero
value is an original basis vector, a copy, or a sum of two
quadratic-zero values.

For row 350 the first graph forces B≤1. If B=0 the same argument as
above applies. If B=1, the row has c₀≤1 and K=4+M+N+d−D=16, so
`31≤A≤2K−B=31`. The 31 quadratic-zero ADD/SUB reads are exactly 31
distinct basis directions, because at least 31 distinct basis
directions occur. The sole mixed source is therefore a single basis
direction u. Every later quadratic-nonzero value has linear part
either zero or u. Prove this by scanning the trace: quadratic values
start with zero linear part, MUL resets the linear part to zero,
COPY preserves it, two quadratic sources XOR it, and there is only
one injection. Every useful cancellation is thus an alias of u.
Every pure ADD/SUB in this case has two different basis directions
as sources, and none reads u. We allow the full d tokens in K.

Start with 32 singleton coordinate components. Scan the trace.
For an ADD/SUB of two nonzero pure directions supported in distinct
components, merge those components. Nothing else merges components.
All nonzero pure directions are supported in one final component,
including a possible cancellation alias of u. Let a count merges,
and t count final singleton coordinates touched by a pure ADD/SUB
source read (including the pure read of a mixed ADD/SUB). A merge
and a first singleton touch cannot be the same instruction, and
first touches of distinct final singletons cannot share an
instruction. Indeed, a source with a touched singleton coordinate
must be that basis direction, and two distinct nonzero singleton
sources would merge. A merging or touching instruction reserves
a separate token under the first-direction matching. Consequently
`a+t ≤ K`.

Every non-touched singleton is one of the c₀ unobserved basis
directions: before its first touch, COPY can propagate it but no
other operation can propagate it out of a pure copy of that basis
direction. For row 350 the only exceptional propagation has the
same basis direction and occurs after its mixed touch. Waive the
demands for the t touched singleton components.

Give each untouched singleton four left nodes and each component
of size at least two six left nodes. Their neighbors are exact
operand read occurrences in that component. For a singleton, the
coordinate contraction of the 16 target forms has rank four. For
two distinct coordinates i,j in a larger component, contractions
by i, j and i+j each have rank at least four. These three cuts
require at least 12 operand incidences in total, with each read
occurrence participating at most twice. The larger component
therefore has at least six distinct neighboring occurrences. The
rank facts for the two-coordinate cuts and the disjoint slot sum
were checked in attempt 298's ComponentHall module.

The neighborhoods of distinct components are disjoint. Selecting
four or six occurrences in each component gives a matching for
every valid trace in these cases. In the row relaxation we replace
the component neighborhoods by all 2P occurrence slots and require
only `6(32−K)−2c₀` of the left nodes. Enlarging the neighborhoods
and dropping demands preserve a matching, so a deficit here also
excludes a trace. The 21 disclosed rows have either an arrival
deficit or a component deficit. The native census join and
trace-to-component construction are not yet integrated in the
kernel score theorem.

## Fixed-history co-resident pairs

The independent diagnostic projects each required output wedge
through the span of all simultaneous product pairs with at most
s slow ports, for s=0 or 1. Choosing a basis of the projected
output space, Gaussian elimination supplies distinct pivot
product events from the actual trace if the history is realized.
There are at least the corresponding quotient dimensions many
events with more than s slow operands. Summing the two nested
cardinality cuts pays one unit per slow operand occurrence. Each
pair is allowed at any cut where both operands coexist, and the
simulation can keep stale linear operands across omitted quadratic
writes. The scope of this probe is the saved linear schedule,
input labeling and specified cancellation masks.
