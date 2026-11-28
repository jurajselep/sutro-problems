"""Check storage cost and distinguish the adjoint schedule from input relabeling."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

from adjoint_a import WORK, parse_ir_to_ssa, solve_tier_exact
from exact_alloc import addr_cost, emit_ir_from_ssa, verify_and_score_ir
from matmul import matmul as mm

def compare(original, result):
    words = []
    for path in (original, result):
        text = path.read_text()
        _, ops, outputs = mm._parse(text)
        cost = Counter(exit=sum(map(addr_cost, outputs)))
        words.append(tuple(code for code, _ in ops if code != "copy"))
        for code, args in ops:
            srcs = (args[0], args[1]) if code != "copy" and len(args) == 2 else args[1:]
            cost[code] += sum(map(addr_cost, srcs))
        assert sum(cost.values()) == verify_and_score_ir(text)
        print(path.name, dict(cost), "total", sum(cost.values()), flush=True)
    assert len(words[0]) == len(words[1]) == 112
    distance = sum(x != y for x, y in zip(*words))
    assert distance
    for name, word in zip(("incumbent", "adjoint"), words):
        print(name, "opcode word", "".join(op[0] for op in word))
    print("opcode Hamming distance", distance)
    print("candidate SHA256", sha256(result.read_bytes()).hexdigest())

if __name__ == "__main__":
    result = Path(sys.argv[1])
    compare(WORK / "incumbent.ir", result)
    pg, _ = parse_ir_to_ssa(result.read_text())
    best = verify_and_score_ir(result.read_text())
    for tier in (7, 8):
        assignment, score, optimal = solve_tier_exact(pg, max_tier=tier, time_limit=8)
        print("tier cap", tier, "cost", score, "optimal", optimal, flush=True)
        if assignment and score < best:
            ir = emit_ir_from_ssa(pg, assignment)
            assert verify_and_score_ir(ir) == score
            (WORK / "audit_polished.ir").write_text(ir)
            best = score
