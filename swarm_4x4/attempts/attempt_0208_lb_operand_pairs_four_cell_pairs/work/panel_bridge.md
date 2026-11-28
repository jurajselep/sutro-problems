# Scope of the panel probe

Suppose an actual trace has eight pairwise distinct nonzero operand directions, with zero quadratic projection at the chosen uses. Suppose its selected products include every edge of a 4-by-4 complete bipartite panel on those directions, and at most one selected product reads above address four. Drop that product when it exists.

Partition each direction's availability into maximal consecutive runs at full instruction boundaries. Each retained product witnesses intersection of the runs of its endpoints. If there is at most one four-cell return in the whole trace, at most one direction has two runs containing retained product endpoints. Assign its incident edges to the corresponding run copies. At any boundary at most four distinct runs can overlap. The same direction's separate maximal runs are disjoint.

Order the runs by starting boundary. For a prefix of that order, every prefix vertex with a neighbor in the suffix is still available at the starting boundary of the next run. Its intersection with its suffix neighbor occurs at or after that starting boundary. This also holds on tied starts. Thus every proper prefix has at most three such vertices, since the next run likewise occupies a cell. This is the necessary vertex-separation condition used by panel_split.py.

The enumeration rejects all of those graphs, including all 16 ways of dropping one edge and all one-vertex splits. Under the panel hypothesis this forces at least two actual cheap returns regardless of how they are reconstructed. The rest of the implication to cost at least 448 is checked by Lean. The panel hypothesis and the finite enumeration are outside that checked theorem.
