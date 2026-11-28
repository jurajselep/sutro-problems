"""Five crossing cheap-use gaps with staged or recomputed quadratic operand."""
from pathlib import Path
from joint_windows import basis_of, load_trace
from matmul import score_4x4

primary = Path("candidate/best_4x4.ir").read_text().splitlines()
pre = ["copy 104,4", "mul 4,1,2", "copy 100,4", "copy 4,104",
       "mul 101,1,2", "mul 102,3,4"]
start = ["mul 101,1,2", "mul 102,3,4"]
post = ["copy 103,4", "copy 4,104"]
for name, write in [("reload", "copy 4,100"), ("recompute", "mul 4,1,2")]:
    ir = "\n".join([primary[0], *pre, *start, write, *post, *primary[1:]]) + "\n"
    path = Path(f"work/{name}.ir")
    path.write_text(ir)
    trace = load_trace(path)
    cut, end = len(pre), len(pre) + len(start) + 2
    prior = {v: i for i, row in enumerate(trace[:cut]) for v in row["reads"]}
    later = {v: i for i, row in reversed(list(enumerate(trace[cut:end],cut)))
             for v in row["reads"]}
    crossing = list(prior.keys() & later.keys())
    assert len(crossing) == len(basis_of(crossing)) == 5
    births = [row["birth"] for row in trace[cut:end] if row["cheap_birth"]]
    imports = sum(len(row["imports"]) for row in trace[cut:end])
    rank = len(basis_of([*births, *crossing])) - len(basis_of(births))
    print(name, score_4x4(ir), rank, imports,
          sorted((prior[v],later[v]) for v in crossing))
