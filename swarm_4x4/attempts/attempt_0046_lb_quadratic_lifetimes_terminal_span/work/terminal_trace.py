"""Build a classical counterexample to a second above-four quadratic charge."""
from pathlib import Path

from matmul import score_4x4
from matmul import matmul as mm


def witness(cheap_outputs, parked_partial=False):
    inputs = list(range(5, 37))
    outputs = list(range(37, 53))
    outputs[:cheap_outputs] = range(1, cheap_outputs + 1)
    ops = []
    parked = 53

    def emit_output(index, accumulator, temporary, destination, terms=4):
        i, j = divmod(index, 4)
        for k in range(terms):
            a, b = inputs[4 * i + k], inputs[16 + 4 * k + j]
            ops.append(("mul", (temporary if k else accumulator, a, b)))
            if k:
                ops.append(("add", (destination if k == terms - 1 else accumulator,
                                    accumulator, temporary)))

    # Delay all cheap commitments until the twelve/thirteen high outputs are done.
    for index in range(cheap_outputs, 16):
        emit_output(index, 1, 2, outputs[index])
    if parked_partial:
        # Keep address 1 available through all reductions, then finish
        # C[0,0] at address 1 using the parked partial and its final product.
        assert cheap_outputs == 4
        emit_output(1, 1, 2, 2)
        emit_output(2, 1, 3, 3)
        emit_output(0, 1, 4, parked, terms=3)
        emit_output(3, 1, 4, 4)
        ops.append(("mul", (1, inputs[3], inputs[28])))
        ops.append(("add", (1, 1, parked)))
    else:
        emit_output(0, 1, 2, 1)
        emit_output(1, 2, 3, 2)
        if cheap_outputs == 4:
            # Finish output 2 in slow memory. Its value survives output 3's
            # entire reduction and is read exactly once by the final copy.
            emit_output(2, 3, 4, parked)
            emit_output(3, 3, 4, 4)
            ops.append(("copy", (3, parked)))
        else:
            emit_output(2, 3, 4, 3)

    ir = "\n".join([",".join(map(str, inputs)),
                    *(f"{op} {','.join(map(str, args))}" for op, args in ops),
                    ",".join(map(str, outputs))]) + "\n"
    return ir


def inspect(ir):
    inputs, ops, outputs = mm._parse(ir)
    memory = {a: frozenset({(k,)}) for k, a in enumerate(inputs)}
    live = set(outputs)
    all_cuts = set()
    for i in reversed(range(len(ops))):
        opcode, (dst, *sources) = ops[i]
        if dst in live:
            all_cuts.add(i)
            live.remove(dst)
            live.update(sources)
    expensive_q = []
    exact_products = 0
    final_writes = {address: max(i for i, (_, args) in enumerate(ops, 1)
                                  if args[0] == address) for address in outputs}
    for i, (opcode, (dst, *sources)) in enumerate(ops):
        values = [memory[source] for source in sources]
        for source, value in zip(sources, values):
            if source > 4 and any(len(monomial) == 2 for monomial in value):
                expensive_q.append((i + 1, opcode, source, len(value)))
        if opcode == "mul":
            memory[dst] = frozenset(a + b for a in values[0] for b in values[1])
            exact_products += i in all_cuts
        elif opcode == "add":
            assert not values[0] & values[1]
            memory[dst] = values[0] | values[1]
        elif opcode == "copy":
            memory[dst] = values[0]
    exits = sum(a > 4 for a in outputs)
    # Here every polynomial is a nonzero sum of pairwise distinct monomials,
    # so ordinary and exact quadratic liveness agree for all product gates.
    return score_4x4(ir), exits, expensive_q, exact_products, {
        a: i for a, i in final_writes.items() if a <= 4
    }


if __name__ == "__main__":
    for cheap, partial in ((3, False), (4, False), (4, True)):
        ir = witness(cheap, partial)
        suffix = "_add" if partial else ""
        Path(f"work/terminal_{cheap}{suffix}.ir").write_text(ir)
        score, exits, expensive, products, writes = inspect(ir)
        print(f"cheap={cheap} score={score} E4={exits} Q4={len(expensive)} P={products}")
        print("  cheap final writes", writes, "above-four quadratic reads", expensive)
        assert exits + len(expensive) == 13 and products == 64
        if partial:
            _, ops, _ = mm._parse(ir)
            assert all(1 in src for op, (_, *src) in ops if op == "add")
