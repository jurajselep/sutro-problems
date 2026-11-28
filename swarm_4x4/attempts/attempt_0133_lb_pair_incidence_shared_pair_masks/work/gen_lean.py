"""Emit Lean data for an independent inverse check of the JSON witness."""
import json
from pathlib import Path

from probe import active

def inverse(rows):
    augmented = [row | (1 << (32 + i)) for i, row in enumerate(rows)]
    for col in range(32):
        pivot = next(i for i in range(col, 32) if augmented[i] >> col & 1)
        augmented[col], augmented[pivot] = augmented[pivot], augmented[col]
        for i in range(32):
            if i != col and augmented[i] >> col & 1:
                augmented[i] ^= augmented[col]
    assert [row & ((1 << 32) - 1) for row in augmented] == [1 << i for i in range(32)]
    return [row >> 32 for row in augmented]

def matrix(directions, edges, f):
    picked = [(directions[u], directions[v]) for u, v, t in edges if active(f, t)]
    rows = []
    for i in range(32):
        row = 0
        for u, v in picked:
            if u & (1 << i):
                row ^= v
            if v & (1 << i):
                row ^= u
        rows.append(row)
    return rows

def lean_array(xs):
    return '#[' + ', '.join(map(str, xs)) + ']'

source = Path('work/WitnessTemplate.lean').read_text()
for case, filename in (('', 'witness.json'), ('36', 'witness36.json')):
    record = json.loads((Path('work') / filename).read_text())
    directions, edges = record['directions'], record['edges']
    source = source.replace(f'DIRECTION{case}_DATA', lean_array(directions))
    source = source.replace(f'EDGE{case}_DATA', '[' + ', '.join(map(str, map(tuple, edges))) + ']')
    inverses = [inverse(matrix(directions, edges, f)) for f in range(1, 16)]
    data = ',\n'.join('    ' + lean_array(row) for row in inverses)
    source = source.replace(f'INVERSE{case}_DATA', '#[\n' + data + '\n  ]')
Path('candidate/lean/Matmul4x4/Proofs/Cap443WeightedWitness.lean').write_text(source)
