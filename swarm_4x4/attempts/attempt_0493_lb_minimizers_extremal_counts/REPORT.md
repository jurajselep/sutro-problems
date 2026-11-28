RESULT The cached frequent-surplus integer projection admits 622 tuples at cap 448. No strict gain established yet.
CHANGE Compared all four peer Matmul4x4 source trees to snapshot 0196 and saved the full diffs under work/.
CHECKS The peer IRs match the current frozen IR byte for byte. Recursive comparison reproduced the named source changes.
DID NOT WORK The initial aggregate projection alone remains feasible at cap 448.
RISKS The aggregate scan contains no physical instruction boundaries or version identities.
NEXT LEVER Test a common physical cut with the new original-residency and deadline-quotient constraints.
