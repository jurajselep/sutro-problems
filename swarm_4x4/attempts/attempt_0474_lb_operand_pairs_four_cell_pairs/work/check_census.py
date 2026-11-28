"""Check coverage and equality of the generated and solver-free replay censuses."""
import re
from pathlib import Path

here = Path(__file__).parent
expected = {(i,j) for i in range(78,103) for j in range(i,103)}

def read(path):
    rows = {}
    for line in path.read_text().splitlines():
        match = re.fullmatch(r'[\[(](\d+), (\d+)[\])] (?:any|no-slow) integer-certified (\d+)',line)
        assert match is not None,line
        i,j,cost = map(int,match.groups())
        assert (i,j) not in rows
        rows[i,j] = cost
    assert set(rows) == expected, path
    return rows

for mode, floor, origin in [('any',667,665),('slow',669,668)]:
    generated = read(here/f'dual-wide-{mode}.log')
    replayed = read(here/f'verify-wide-{mode}.log')
    assert generated == replayed
    assert replayed.pop((85,85)) == origin
    assert min(replayed.values()) == floor
    print(mode,len(replayed)+1,origin,floor)
branch = (here/'branch-verify.log').read_text().splitlines()
assert len(branch)==3 and all(line.endswith('669') for line in branch)
