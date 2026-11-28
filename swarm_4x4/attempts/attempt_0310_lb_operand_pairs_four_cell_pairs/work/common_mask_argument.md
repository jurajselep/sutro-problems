# The full-rank cap for a fixed near-character mask

For four incident tags of rank four, write the dual character basis as
(e_1,ldots,e_4), with (e_i) selecting just occurrence (i). Set
(a=e_1+e_2+e_3+e_4). The five characters contributing positive excess
are (C={a,a+e_1,ldots,a+e_4}). Character (a) contributes two.
Each of the other four contributes one.

The XOR of all five elements of (C) is zero. Any nonempty proper subset
has nonzero XOR. If it contains the center, write its XOR as
((1+|I|)a+sum_{iin I}e_i), with coefficients in the binary field.
If it omits the center, use (|I|a+sum_{iin I}e_i). Independence of
the (e_i) leaves only the empty subset and the whole set as zero sums.

Conversely, take any five-element set (C) with total XOR zero and no
nonempty proper subset with XOR zero. Choose any element (a) as
center, and write the others as (b_i). The four (e_i=a+b_i) are
independent. A dependence among a subset of the (e_i) would be a
zero-XOR subset of the (b_i), with (a) included if the number of
terms is odd. This is a proper nonempty subset of (C). Also
(sum_i e_i=sum_i b_i=a). Taking the dual tags therefore realizes
(C) with the chosen center.

For a nonempty fixed near set (S), the optimal local cap over full-rank
stars is (1+max_C |Scap C|). The cap for the empty set is zero.
For an XOR line of three characters the maximum intersection is two,
giving cap three. At the graph level the three-unit cap replaces the
size-only cap of four wherever the star has full tag rank. Both
nonzero contributions in the replayed witness occur in the singular
components of the respective parity graphs.

The circuit formula and the frontier census are finite cross-checks.
The Lean proposal certifies the XOR-line specialization and the
absolute six-unit bound, and connects them to the actual physical
operand list and failed-leaf bound of every valid program.
