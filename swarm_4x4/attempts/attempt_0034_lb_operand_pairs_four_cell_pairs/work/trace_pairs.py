"""Check four-cell operand co-residence and the charged cover on valid IR."""
import itertools
import sys
from pathlib import Path

from matmul import matmul as mm


def trace(ir):
    score = mm.score_4x4(ir)
    inputs, ops, outputs = mm._parse(ir)
    ops = [(op, [args[0], *args] if op != "copy" and len(args) == 2 else args)
           for op, args in ops]
    live = set(outputs)
    potentially_essential = set()
    for index in reversed(range(len(ops))):
        op, (dst, *srcs) = ops[index]
        if op == "mul":
            if dst in live:
                potentially_essential.add(index)
            live.discard(dst)
        elif dst in live:
            live.remove(dst)
            live.update(srcs)

    # Ignore square terms as in Lean's off-diagonal quadratic projection.
    memory = {addr: (1 << index, frozenset()) for index, addr in enumerate(inputs)}
    seen_high = set()
    full, cheap = 32, 4
    products = outside_reads = nonmul_zero = reads = 0
    mixed = 0
    available_pairs = set()
    used_pairs = set()
    additions = 0

    def resident_pairs():
        eligible = [lin for addr, (lin, quad) in memory.items()
                    if addr <= 4 and lin and not quad]
        return {tuple(sorted((a, b))) for a, b in itertools.combinations(eligible, 2)
                if a != b}

    available_pairs |= resident_pairs()
    for index, (op, (dst, *srcs)) in enumerate(ops):
        vals = [memory[a] for a in srcs]
        reads += len(srcs)
        outside_reads += sum(a > 4 and not q for a, (_, q) in zip(srcs, vals)) if op == "mul" else 0
        nonmul_zero += sum(not q for _, q in vals) if op != "mul" else 0
        if op == "copy":
            lin, quad = vals[0]
            if dst <= 4 and lin and not quad:
                cheap += 1
        elif op in {"add", "sub"}:
            (a, q), (b, r) = vals
            lin, quad = a ^ b, q ^ r
            if quad and rank(quad) > 2:
                assert q and r or quad in seen_high
                seen_high.add(quad)
            if lin and not quad:
                full += 1
                cheap += dst <= 4
                additions += 1
        else:
            (a, q), (b, r) = vals
            lin = 0
            quad = frozenset((i, j) for i in range(32) for j in range(i+1,32)
                             if ((a >> i & 1) & (b >> j & 1)) ^ ((a >> j & 1) & (b >> i & 1)))
            if index in potentially_essential and quad:
                assert not q and not r
                products += 1
                cheap += sum(addr > 4 for addr in srcs)
                if max(srcs) <= 4:
                    pair = tuple(sorted((a, b)))
                    assert pair in resident_pairs()
                    used_pairs.add(pair)
        memory[dst] = (lin, quad)
        mixed += bool(lin and quad)
        before = len(available_pairs)
        available_pairs |= resident_pairs()
        assert len(available_pairs) - before <= (3 if dst <= 4 and lin and not quad else 0)

    paid = 2 * (products + len(seen_high)) + full + cheap
    budget = reads + outside_reads + 36
    shorter = full + cheap <= nonmul_zero + outside_reads + 36
    assert paid <= budget
    assert paid < budget or shorter
    return dict(score=score, products=products, used_pairs=len(used_pairs),
                available_pairs=len(available_pairs), N0=nonmul_zero, M4=outside_reads,
                slack=budget-paid, pure_charge=shorter, mixed_writes=mixed,
                linear_additions=additions)


def rank(quad):
    basis = {}
    rows = [0] * 32
    for a, b in quad:
        rows[a] |= 1 << b
        rows[b] |= 1 << a
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot in basis:
                row ^= basis[pivot]
            else:
                basis[pivot] = row
                break
    return len(basis)


for arg in sys.argv[1:]:
    print(arg, trace(Path(arg).read_text()))

lines = Path(sys.argv[1]).read_text().strip().splitlines()
first_input = lines[0].split(",")[0]
first_output = lines[-1].split(",")[0]
mixed = [lines[0], f"copy 100,{first_input}", *lines[1:-1],
         f"add 101,100,{first_output}", *[f"sub {dst},101,{first_output}" for dst in range(102,108)],
         lines[-1]]
print("mixed-write control", trace("\n".join(mixed)))
