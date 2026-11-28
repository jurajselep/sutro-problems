"""Emit ordinary Lean certificates for quotient-independent reads."""
import json
from pathlib import Path
from joint_windows import basis_of, insert, load_trace

def coordinates(mask):
    indices = []
    while mask:
        low = mask & -mask
        indices.append(low.bit_length() - 1)
        mask ^= low
    return indices

def monomial(index):
    if index < 32:
        return [index]
    return list(divmod(index - 32, 32))

def witness(trace, lo, end):
    births = [r["birth"] for r in trace[lo:end] if r["cheap_birth"]]
    reads = [v for r in trace[lo:end] for v in r["reads"]]
    span = basis_of(births)
    selected = []
    for i, value in enumerate(reads):
        before = len(span)
        insert(span, value)
        if len(span) > before:
            selected.append(i)

    # Row elimination also records how input rows contribute to each pivot.
    # Inverting this operation gives one dual functional per selected read.
    rows = [*basis_of(births).values(), *(reads[i] for i in selected)]
    pivots = {}
    for index, row in enumerate(rows):
        selector = 1 << index
        while row:
            lead = row.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = (row, selector)
                break
            prior, provenance = pivots[lead]
            row ^= prior
            selector ^= provenance
        assert row

    columns = []
    for j in range(len(rows)-len(selected),len(rows)):
        dual = 0
        for lead, (row, selector) in sorted(pivots.items()):
            if ((row & dual).bit_count() ^ (selector >> j)) & 1:
                dual ^= 1 << lead
        assert all((row & dual).bit_count() % 2 == (i == j) for i,row in enumerate(rows))
        columns.append([monomial(i) for i in coordinates(dual)])
    return selected, columns

if __name__ == "__main__":
    trace = load_trace(Path("candidate/best_4x4.ir"), include_exit=True)
    stats = json.loads(Path("work/joint_exit.json").read_text())
    blocks = [(lo,end) for lo,end,*_ in stats["optima"]["joint"][1]]
    no_exit = json.loads(Path("work/joint_windows.json").read_text())
    shortest = tuple(no_exit["shortest_new_five"][:2])
    texts = [Path("work/replay_header.lean").read_text()]
    for n,(lo,end) in enumerate([*blocks,shortest]):
        selected, columns = witness(trace,lo,end)
        exits = 'bestProgram.outputs' if end == len(trace) else '[]'
        end = min(end, len(trace)-1)
        texts.append(f"""
private def block{n} := piece {lo} {end}
private def state{n} := advance init (bestProgram.ops.take {lo})
private def rows{n} : List Nat := {selected}
private def cols{n} : List (List Monom) := {columns}
private theorem certificate{n} : Certificate 4 {exits} state{n}.1 block{n} {len(selected)} := by
  exact sampled _ rows{n} cols{n} (by decide) (by decide) (by decide) (by decide)
""")
    texts.append(Path("work/replay_footer.lean").read_text())
    Path("work/JointReplay.lean").write_text("".join(texts))
