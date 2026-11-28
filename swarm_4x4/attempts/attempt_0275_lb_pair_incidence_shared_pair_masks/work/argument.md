# Inverse relations on common adjacency images

Let A_f be a binary physical adjacency, X the common direction matrix, and
Ω_f = X A_f Xᵀ the invertible target on 32 coordinates. For x and y in
W_f = im A_f, define B_f(x,y) = uᵀ y with A_f u = x. This is independent
of the lift u, because A_f is symmetric and y belongs to its image.
It is a nondegenerate alternating form on W_f.

For two rank-32 adjacencies, the rank test for the sum on the common image
is redundant. Give W_f ⊕ W_g the form B_f ⊕ B_g. The map sending (x,y)
to x+y has kernel the diagonal copy of the intersection, of dimension k.
The dual of this map, identified through the nondegenerate form, has
image the orthogonal complement of that kernel. The composition is
A_f+A_g. If the form restricted to the kernel has rank s, its radical
has dimension k−s, so the composition has rank 64−2k+s. Thus the
lower bound on s is exactly the existing rank lower bound on A_(f+g).

For a single character, S_f = A_f Xᵀ Ω_f⁻¹ maps the target into W_f
and is a section of X restricted to W_f. For x in W_f and target z,
the definition gives B_f(S_f z,x) = zᵀ Ω_f⁻¹ Xx. Therefore the kernel
of X on W_f is orthogonal to the section's image. With
K_f x = x−S_f Xx, the inverse form splits as

```
B_f(x,y) = (Xx)ᵀ Ω_f⁻¹ Xy + B_f(K_f x,K_f y).
```

The second summand has rank at most rank(A_f)−32, the dimension of
the kernel of X on W_f. For an inverse-zero triple the target terms
cancel. On the common image and any subspace of it, the rank of the
sum of the three graph forms is at most the sum of their rank surpluses.

Lean checks the rank-32 transfer using an injective 32-bit code for
each image and attaches it to one tagging of the exact program
products. The higher-rank correction and finite calculation are
mathematical and computational steps outside that certificate.

## Isolated four-cycles

Graphs of separate physical components are block diagonal, so each
local common image embeds into the global common image and the
restriction of each inverse pairing agrees with the local pairing.
This applies to an isolated simple four-cycle with four nonzero
tags, including repeated tags. It requires no constraint on the
degrees of vertices in other components.

Both local implementations find 420 oriented tag assignments whose
total active nullity is at most two. They all have nullity zero and
yield 35 distinct systems of obstructing inverse triples. Each
obstructing triple has local sum rank four. Put e_f = (rank(A_f)−32)/2. Each obstructing triple requires
e_f+e_g+e_h ≥ 2. The exhaustive replay finds minimum total e_f equal to 8
for every one of the 35 systems. It suffices to
enumerate 0, 1 and 2 for each variable, since truncation to two
preserves the inequalities.

For ((P,D)=(36,51)), endpoint incidence allows at most
4D+8P−480 = 12 units of total active nullity plus rank surplus,
before charging physical branching. Thus an isolated four-cycle
with active nullity at most two is impossible. For example, this
applies when five characters have adjacency rank at least 34, since
the remaining active nullity across the entire graph is then at most
two. Major counts defined by **active support size** alone are
insufficient for that inference. The argument does not force a
four-cycle to exist, and this scoped exclusion does not change the
universal cost bound.

## Removing the six rank-major subcase at (36,51)

The same local rank test on simple six-cycles enumerates 4,830
dihedral representatives at active nullity zero and 3,360 at active
nullity two. All exceed the available rank-surplus budget. The
short-cycle enumerator also finds no nonzero-tag triangle or
five-cycle with total active nullity at most two.

If six characters have adjacency rank at least 34, their surplus
already spends all 12 units. Thus the graph has no branch excess or
active nullity and every vertex attains its visibility ceiling.
All physical tags are nonzero, since a zero tag lowers the local
visibility ceiling at its endpoints of degree one or two. A
parallel pair would form a component of two degree-two vertices.
Its tags are distinct by equality in the visibility ceiling.
A character selecting both exists and gives positive active nullity
on that component after cancellation. Loops are impossible for
nonzero exact wedges. The physical graph is therefore simple.

Its 15 path components each have an odd edge count by the
zero-nullity path argument of attempt 252. They use at least 30
vertices and have zero weighted nullity under the existing
extension specialization with all weights nonzero. At most 21
vertices remain for cycles of length at least seven. A weighted
cycle contributes at most two nullity units if even and one if
odd, by the even principal subpath. At least 23 vertices would be
needed for five units (two even cycles and an odd one), and all
other ways to reach five require more. Total weighted nullity is
at most four.

The existing rank-one specialization compresses the weighted
51-vertex adjacency to rank eight through the 32-by-51 surjective
direction map. Each multiplication by the map or its transpose
loses at most 19 rank, so the adjacency has rank at most 46, and
its weighted nullity is at least five. This rules out the six
rank-major subcase of (36,51). It uses the new inverse-triple
obstruction to remove short cycles, then applies the earlier
weighted specialization. It does not equate rank-major and
support-major counts.
