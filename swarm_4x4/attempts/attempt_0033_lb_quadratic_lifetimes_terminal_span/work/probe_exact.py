from pathlib import Path

from matmul import matmul


def counts(ir):
    inputs, ops, outputs = matmul._parse(ir)
    linear = {address: {index} for index, address in enumerate(inputs)}
    quadratic = {address: set() for address in inputs}
    history = []
    q1 = 0
    for op, (dest, *src) in ops:
        ls = [linear[a] for a in src]
        qs = [quadratic[a] for a in src]
        q1 += sum(a > 1 and bool(q) for a, q in zip(src, qs))
        if op == "mul":
            l, q = set(), set()
            for i in ls[0]:
                for j in ls[1]:
                    if i != j:
                        q.symmetric_difference_update({tuple(sorted((i, j)))})
        elif op == "copy":
            l, q = ls[0], qs[0]
        else:
            l, q = ls[0] ^ ls[1], qs[0] ^ qs[1]
        linear[dest], quadratic[dest] = l, q
        history.append((op, dest, src, qs, q))
    result = []
    for exact in (False, True):
        live = set(outputs)
        products = 0
        for op, dest, src, qs, q in reversed(history):
            if dest not in live:
                continue
            live.remove(dest)
            if op == "mul":
                products += bool(q)
            elif not exact or q:
                live.update(a for a, sq in zip(src, qs) if not exact or sq)
        result.append(products)
    return (*result, q1)


original = Path("candidate/best_4x4.ir").read_text()
inputs, ops, outputs = matmul._parse(original)
a = 1 + max(inputs + outputs + [a for _, addresses in ops for a in addresses])
b, product, zero = a + 1, a + 2, a + 3
lines = original.splitlines()
witness = "\n".join([
    lines[0], f"copy {a},{inputs[0]}", f"copy {b},{inputs[1]}", *lines[1:-1],
    f"mul {product},{a},{b}", f"sub {zero},{product},{product}",
    f"add {outputs[0]},{outputs[0]},{zero}", lines[-1],
])
Path("work/cancelled_product.ir").write_text(witness + "\n")
for label, ir in [("incumbent", original), ("cancelled product", witness)]:
    p, exact, q1 = counts(ir)
    print(f"{label}: score={matmul.score_4x4(ir)}, P={p}, P_exact={exact}, Q1={q1}, slack={2*q1-exact-32}")
assert counts(witness)[0] == counts(witness)[1] + 1
