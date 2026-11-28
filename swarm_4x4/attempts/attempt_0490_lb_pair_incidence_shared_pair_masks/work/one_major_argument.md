# The archived (40, 2, 44, 4, 0, 1, 2) profile

The seven entries are product count, frequent count, direction count, branch excess,
zero-tag leaf count, major count and near count. Exact degree accounting gives
32 nonleaves and 12 leaves. The two frequent directions already consume all
four units of branch excess. Thus there are 30 degree-two and two degree-four
directions. The zero-tag leaf count is zero.

Let h be the unique major character and a and b the two near characters on the
same physical tagging. The common-program budget gives F ≤ (2+4)·2 = 12.
Each leaf contributes at least one near failure, since it fails at least two
characters in total and there is one major. Consequently each of the twelve
leaves fails exactly one near character. Every failure in a nonzero character
occurs at support size ≥33. It follows that the entire failure set of each leaf
is either {h,a} or {h,b}. In particular this step uses the total on all leaves,
rather than allowing each leaf to choose a different program or tagging.

For every unordered pair of nonzero characters, the exact GF(16) table has at
most one nonzero tag which admits a functional with failure set contained in
that pair. This is checked independently in single_major.py using the inversion
table of attempt 165. Since all failures are visible at their tags, the twelve
leaves collectively have tags in a set of cardinality at most two.

For any nonzero tag t, the seven nonzero characters annihilating t have total
support at least 7·32 = 224. A bivalent star visits at most six characters of
this hyperplane, by the XOR union identity and the single-tag cap of four.
The degree-four stars visit at most seven each. Thus the nonleaf capacity is
at most 30·6+2·7 = 194. If there is only one leaf tag, the annihilator of that
tag has no leaf visits at all. If there are two leaf tags t and u, the
annihilator of t forces at least ceil((224−194)/4) = 8 leaves tagged u, and the
annihilator of u forces at least eight tagged t. There are only twelve leaves,
giving the contradiction in either case.
