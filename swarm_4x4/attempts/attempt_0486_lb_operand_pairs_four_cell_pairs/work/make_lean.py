"""Initialize the new scan from attempt 362's common read-slot lemmas."""
from pathlib import Path

root = Path(__file__).resolve().parents[1]
attempt = next(root.parent.glob("attempt_0362_*"))
src = (attempt / "candidate/lean/Matmul4x4/Proofs/HallInjection.lean").read_text()
src = src.replace("HallInjection", "MixedSupply")
prefix = src[:src.index("private theorem hallScan")]
prefix = prefix[:prefix.index("/-- Before a mixed write")] + prefix[prefix.index("private theorem write_prop"):]
a = prefix.index("private theorem vadd_zero")
b = prefix.index("private theorem read_pair_zero")
prefix = prefix[:a] + prefix[b:]
a = prefix.index("private theorem pairPayment")
b = prefix.index("/-- One pure source")
prefix = prefix[:a] + prefix[b:]
prefix = prefix[:prefix.index("private theorem pure_of_no_mix")]
(root / "work/MixedSupply.lean").write_text(prefix)
