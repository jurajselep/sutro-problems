"""Extract and verify a binary contraction separating the false pair at gate 114."""
from pathlib import Path
import sys

from dual_ports import basis, build, contained, dual_choices, form_rows, prepare, tagged_forms


def dot(a, b):
    return (a & b).bit_count() % 2


def separator(annihilate, detect):
    pivots = basis([*annihilate, detect])
    span = basis(annihilate)
    assert not contained((detect,), span)
    # The remainder is supported on free coordinates of the annihilator.
    reduced = detect
    for row in span:
        if reduced & (1 << (row.bit_length() - 1)):
            reduced ^= row
    witness = reduced & -reduced
    for row in reversed(span):
        if dot(row, witness):
            witness ^= 1 << (row.bit_length() - 1)
    assert len(pivots) == len(span) + 1
    assert dot(witness, detect) and not any(dot(witness, a) for a in annihilate)
    return witness


def probe(path, index, tested_threshold=None):
    trace = build(path)
    cost, _, args, _, _, quad, ends = trace
    cut, stop = sorted(ends)[index - 1], max(ends)
    prepared = prepare(trace, cut, stop, None)
    tags = tagged_forms(trace, cut, stop)
    gates = list(dual_choices(trace, cut, stop, prepared, None))
    for step, old, new in gates:
        if old == new:
            continue
        actual = tuple(sorted((v, a) for v, a in args[step] if quad[v]))
        for ports in sorted(old - new):
            assert len(ports) == 2
            versions = [v for v, _ in ports] + [step]
            for rank, group in sorted(prepared[0].items()):
                if not rank:
                    continue
                support = 0
                for _, residual in group:
                    for row in form_rows(residual):
                        support |= row
                coordinates = [i for i in range(32) if support >> i & 1]
                tagged = [[(e, c, form_rows(form)[c]) for e, form in enumerate(tags[v])
                           for c in coordinates] for v in versions]
                spans = [basis(vector for _, _, vector in group) for group in tagged]
                ordinary = [basis(form_rows(quad[v])[c] for c in coordinates)
                            for v in versions]
                print("rank", rank, "versions", versions, "ordinary-accepts",
                      all(contained(ordinary[i], basis(ordinary[i-1] + ordinary[i-2]))
                          for i in range(3)))
                for i in range(3):
                    annihilate = spans[i-1] + spans[i-2]
                    span = basis(annihilate)
                    for e, c, vector in tagged[i]:
                        if not contained((vector,), span):
                            witness = separator(annihilate, vector)
                            for j in (i-1, i-2):
                                assert all(not dot(witness, u) for _, _, u in tagged[j])
                            print(path.name, cost, "cut", index, "step", step, "rejected", ports,
                                  "actual", actual, "vector", versions[i], "epoch", e, "column", c,
                                  "witness", hex(witness), "coordinates", coordinates)
                            break
    cut_actual = [a for s in range(cut + 1, stop + 1) for v, a in args[s] if quad[v]]
    for threshold in (1, 4, 9, 16, 25):
        total = tuple(sum(min(sum((a > threshold) == high for _, a in ports) for ports in gate)
                          for _, _, gate in gates) for high in (False, True))
        local = tuple(min(sum((a > threshold) == high for _, a in ports) for ports in gate)
                      for step, _, gate in gates if step == 114 for high in (False, True))
        if threshold == tested_threshold:
            assert total == tuple(sum((a > threshold) == high for a in cut_actual)
                                  for high in (False, True))
        print("local and suffix minima", threshold, local, total)


if __name__ == "__main__":
    probe(Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) == 4 else None)
