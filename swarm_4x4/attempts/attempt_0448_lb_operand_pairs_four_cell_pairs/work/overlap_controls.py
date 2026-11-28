"""Two valid traces with the same five overlapping use obligations."""
import json
from pathlib import Path
from collections import defaultdict
from matmul import score_4x4
from window_rank import rank

base = Path("candidate/best_4x4.ir").read_text().splitlines()
inputs = list(map(int, base[0].split(",")))
result = {}
for kind, extra in (("independent", 8), ("dependent", 2)):
    prefix = [
        ("mul", 110, 1, 2),  # a,b
        ("mul", 110, 3, 4),  # c,d
        ("add", 1, 1, extra),
        ("mul", 110, 1, 2),  # e,b
        ("mul", 110, 8, 9),  # all five cheap obligations cross this product
        ("mul", 110, 1, 2),  # e,b
        ("sub", 1, 1, extra),
        ("mul", 110, 1, 3),  # a,c
        ("mul", 110, 2, 4),  # b,d
    ]
    ops_ir = [f"{op} " + ",".join(map(str, args)) for op, *args in prefix]
    path = Path(f"work/{kind}_overlap.ir")
    path.write_text("\n".join([base[0], *ops_ir, *base[1:]]) + "\n")
    checked = score_4x4(path.read_text())
    mem = {a: 1 << i for i, a in enumerate(inputs)}
    demands, cheap_imports = [], 0
    uses = defaultdict(list)
    cut = 4
    for t, (op, dst, *src) in enumerate(prefix):
        if op == "mul":
            for a in set(src):
                if a <= 4:
                    uses[mem[a]].append(t)
            if t >= cut:
                demands.extend(mem[a] for a in src if a <= 4)
            mem[dst] = 0
        else:
            if t >= cut:
                cheap_imports += sum(a > 4 for a in src)
            mem[dst] = mem[src[0]] ^ mem[src[1]]
    crossing = [(v, lo, hi) for v, times in uses.items()
                for lo, hi in zip(times, times[1:]) if lo < cut < hi]
    mandatory = [v for v, times in uses.items() if cut in times]
    obligations = set(mandatory) | {v for v, _, _ in crossing}
    assert len(crossing) == len(obligations) == 5 and obligations == set(demands)
    result[kind] = dict(score=checked, rank=rank(demands), slow_imports=cheap_imports,
                        cut=cut, mandatory=mandatory, crossing=crossing)
    print(kind, result[kind])
Path("work/overlap_controls.json").write_text(json.dumps(result, indent=2) + "\n")
