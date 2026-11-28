"""Generate the numerical premises for the frozen 665 partition proof."""
from pathlib import Path
import json

ir = Path("candidate/best_4x4.ir").read_text().splitlines()
memory = {int(addr): 1 << i for i, addr in enumerate(ir[0].split(","))}
reads = []
for line in ir[1:]:
    fields = line.split()
    if len(fields) != 2:
        continue
    op, args = fields
    dst, *src = map(int, args.split(","))
    vals = [memory[a] for a in src]
    reads.append([v for a, v in zip(src, vals) if a <= 4] if op == "mul" else [])
    memory[dst] = 0 if op == "mul" else (vals[0] if op == "copy" else vals[0] ^ vals[1])

windows = json.loads(Path("work/window_rank.json").read_text())["universal"][1]
windows.append(dict(l=windows[-1]["r"] + 1, r=len(reads) - 1, operands=[], rank=0))
print("set_option maxRecDepth 10000")
print("set_option maxHeartbeats 2000000")
print("private def state0 : Mem × Nat := init")
for i, window in enumerate(windows):
    l, r = window["l"], window["r"] + 1
    if i:
        assert l == windows[i - 1]["r"] + 1
    vectors = [v for row in reads[l:r] for v in row]
    operands = window["operands"]
    assert len(operands) == window["rank"] and all(v.bit_count() == 1 for v in operands)
    rows = [vectors.index(v) for v in operands]
    cols = [v.bit_length() - 1 for v in operands]
    print(f"private def block{i} := piece {l} {r}")
    print(f"private def state{i+1} := advance state{i} block{i}")
    print(f"private theorem block{i}_run : runOps state{i}.1 state{i}.2 block{i} = some state{i+1} := by rfl")
    print(f"private theorem block{i}_independent : ContainsPivots (demands 4 state{i}.1 block{i}) {len(rows)} := by")
    print(f"  exact sampled _ {rows} {cols} (by decide) (by decide)")
pairs = ", ".join(f"(block{i}, {w['rank']})" for i,w in enumerate(windows))
print(f"private def blocks : List (List Inst × Nat) := [{pairs}]")
print("private theorem certified : Certified 4 init.1 init.2 blocks :=")
tail = "trivial"
for i in reversed(range(len(windows))):
    tail = f"⟨block{i}_independent, state{i+1}.1, state{i+1}.2, block{i}_run, {tail}⟩"
print("  " + tail)
print("""theorem frozen_window_imports : 24 ≤ importCount 4 bestProgram.ops := by
  exact valid_partition_budget bestProgram 4 blocks rfl certified

#eval importCount 4 bestProgram.ops
#print axioms frozen_window_imports""")
