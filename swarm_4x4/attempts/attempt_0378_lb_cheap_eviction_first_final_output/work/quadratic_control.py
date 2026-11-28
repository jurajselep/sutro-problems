"""Build new controls around the first product of the 665 incumbent."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parents[2]))
from matmul import score_4x4

inputs, first, *tail = (ROOT / "candidate/best_4x4.ir").read_text().splitlines()
assert first == "mul 40,1,3"


def remap(line, mapping):
    op, sep, addresses = line.rpartition(" ")
    return op + sep + ",".join(mapping.get(a, a) for a in addresses.split(","))


prefix_end = tail.index("mul 4,1,8")
assert tail[:prefix_end].count("mul 25,1,2") == 1
reduction = tail.index("add 1,40,1")+1
for name, mapping, prefix, negative in [
    ("encoded_quadratic", {"4": "44"},
     ["mul 4,1,3", "add 4,4,3", "sub 4,4,3", "copy 40,4"], False),
    ("last_quadratic", {"4": "44", "2": "45"},
     ["mul 2,3,3", "mul 4,1,3", "add 4,4,2", "sub 4,4,2",
      "sub 2,2,2", "sub 40,2,4"], True),
]:
    mapped_tail = [remap(line, mapping) for line in tail[:prefix_end]]
    if negative:
        # Cell 2 is first reused as a destination before the prefix ends.
        mapped_tail = [remap(line, {"45": "2"}) if i >= tail.index("mul 2,1,3")
                       else line for i, line in enumerate(mapped_tail)]
    ir_lines = [remap(inputs, mapping), *prefix, *mapped_tail, *tail[prefix_end:]]
    if negative:
        ir_lines[reduction + len(prefix)] = "sub 1,1,40"
    ir = "\n".join(ir_lines) + "\n"
    path = ROOT / "work" / (name + ".ir")
    path.write_text(ir)
    print(name, score_4x4(ir))

# At cap 25, exploit the two initially empty scratch cells in the sparse-high
# witness. Negate the restored product and subtract it in the existing sum.
sparse_path, = ROOT.parent.glob("attempt_0112_*/work/best_r25.ir")
sparse_lines = sparse_path.read_text().splitlines()
assert sparse_lines[3] == "mul 23,1,2"
first_sum = sparse_lines.index("add 23,23,24")
sparse_lines[first_sum] = "sub 23,24,23"
sparse_lines[4:4] = ["mul 25,1,3", "add 23,23,25", "sub 23,23,25",
                     "sub 25,25,25", "sub 23,25,23"]
ir = "\n".join(sparse_lines) + "\n"
(ROOT / "work" / "sparse_last_quadratic.ir").write_text(ir)
print("sparse_last_quadratic", score_4x4(ir))

# Positive control for a necessary expensive cut source. The square is read
# once for encoding and once for recovery. Only the latter is after the cut.
charged_lines = (ROOT / "work" / "last_quadratic.ir").read_text().splitlines()
charged_lines[1] = "mul 46,3,3"
charged_lines[3] = "add 4,4,46"
charged_lines[4] = "sub 4,4,46"
charged_lines[5] = "sub 2,3,3"
ir = "\n".join(charged_lines) + "\n"
(ROOT / "work" / "charged_quadratic.ir").write_text(ir)
print("charged_quadratic", score_4x4(ir))

# A later multiplication reconstructs the missing quadratic direction from
# cheap operands, while the high original square remains unread after the cut.
fresh_lines = charged_lines.copy()
fresh_lines[4:6] = ["mul 2,3,3", "sub 4,4,2", "sub 2,2,2"]
ir = "\n".join(fresh_lines) + "\n"
(ROOT / "work" / "fresh_quadratic.ir").write_text(ir)
print("fresh_quadratic", score_4x4(ir))

# An independent live read of an expensive original occurs in the window.
unrelated_lines = (ROOT / "work" / "last_quadratic.ir").read_text().splitlines()
i = unrelated_lines.index("mul 25,1,45")
unrelated_lines.insert(4, unrelated_lines.pop(i))
ir = "\n".join(unrelated_lines) + "\n"
(ROOT / "work" / "unrelated_quadratic.ir").write_text(ir)
print("unrelated_quadratic", score_4x4(ir))

# Both the overwritten product and its replacement feed the exits. The
# overwrite is itself a useful multiplication, and the cheap cut span lacks P.
mapping = {"4": "44"}
prefix = ["mul 4,1,3", "sub 40,3,4", "mul 4,1,2", "copy 25,4",
          "mul 4,1,3", "add 47,4,4", "sub 40,40,3"]
mapped_tail = [remap(line, mapping) for line in tail[1:prefix_end]] + tail[prefix_end:]
mapped_tail[reduction - 2:reduction - 1] = ["add 1,40,1", "add 1,47,1"]
ir = "\n".join([remap(inputs, mapping), *prefix, *mapped_tail]) + "\n"
(ROOT / "work" / "multiplication_overwrite.ir").write_text(ir)
print("multiplication_overwrite", score_4x4(ir))

# Apply the same encoding to the next output instead. Its partial products
# stay cheap after they combine, unlike the first output's partial at 68.
chain_lines = sparse_path.read_text().splitlines()
chain_birth = chain_lines.index("mul 23,1,7")
chain_reduce = chain_lines.index("add 23,23,24", chain_birth)
chain_lines[chain_reduce] = "sub 23,24,23"
chain_lines[chain_birth + 1:chain_birth + 1] = [
    "mul 25,1,3", "add 23,23,25", "sub 23,23,25",
    "sub 25,25,25", "sub 23,25,23",
]
ir = "\n".join(chain_lines) + "\n"
(ROOT / "work" / "cheap_chain_quadratic.ir").write_text(ir)
print("cheap_chain_quadratic", score_4x4(ir))
