"""A hybrid trace with one rank-six carry across the seventh permanent write."""
from itertools import permutations
from pathlib import Path

from matmul import score_4x4
from matmul import matmul as mm
from strassen_order import USE, COUNTS

# M1..M7 operands on a 2x2 tile, with one-based signed indices.
FORMS = (
    ((1, 4), (1, 4)),
    ((3, 4), (1,)),
    ((1,), (2, -4)),
    ((4,), (3, -1)),
    ((1, 2), (4,)),
    ((3, -1), (1, 2)),
    ((2, -4), (3, 4)),
)


def find_order():
    for order in permutations(range(7)):
        steps = []
        active = set()
        done = [0] * 4
        for index in order:
            if len(active) == 4:
                break
            for routing in permutations(USE[index]):
                pending = set(active)
                ready = []
                for step, (out, sign) in enumerate(routing):
                    last = step + 1 == len(routing)
                    if out not in pending and (not last or sign != 1):
                        break
                    pending.add(out)
                    if done[out] + 1 == COUNTS[out]:
                        ready.append(out)
                else:
                    if ready and len(pending) == 4:
                        continue
                    active = pending.difference(ready)
                    steps.append((index, routing))
                    break
            else:
                break
            for out, sign in USE[index]:
                done[out] += 1
        else:
            return steps
    raise RuntimeError("No spill-free, copy-free product order")


def build():
    inputs = list(range(5, 37))
    outputs = [1, 2, 3, 4] + list(range(41, 53))
    ops = []

    def emit(op, dst, *sources):
        ops.append((op, (dst, *sources)))

    def a(i, k):
        return inputs[4*i + k]

    def b(k, j):
        return inputs[16 + 4*k + j]

    def finish(i, j, ks, acc, tmp, dst, seeded=False):
        for step, k in enumerate(ks):
            if step or seeded:
                emit("mul", tmp, a(i, k), b(k, j))
                emit("add", dst if step == len(ks)-1 else acc, acc, tmp)
            else:
                emit("mul", acc, a(i, k), b(k, j))

    order = find_order()
    parked = 53
    finish(0, 0, [0, 1, 2], 1, 2, parked)

    def tile(i, j):
        ai = [a(i+di, k) for di in range(2) for k in range(2)]
        bi = [b(k, j+dj) for k in range(2) for dj in range(2)]
        active = {}
        done = [0] * 4

        def linear(tags, source, scratch):
            get = lambda t: source[abs(t)-1]
            if len(tags) == 1:
                return get(tags[0])
            emit("add" if tags[1] > 0 else "sub", scratch, *(get(t) for t in tags))
            return scratch

        for product, routing in order:
            free = sorted(set(range(1, 5)).difference(active.values()))
            tmp = free[0]
            left, right = FORMS[product]
            laddr = linear(left, ai, 54)
            raddr = linear(right, bi, 55)
            emit("mul", tmp, laddr, raddr)
            ready = []
            for out, sign in routing:
                if out in active:
                    emit("add" if sign > 0 else "sub", active[out], active[out], tmp)
                else:
                    active[out] = tmp
                done[out] += 1
                if done[out] == COUNTS[out]:
                    ready.append(out)
            for out in ready:
                oi, oj = i + out//2, j + out%2
                acc = active[out]
                spare = min(set(range(1, 5)).difference(active.values()))
                finish(oi, oj, [2, 3], acc, spare, outputs[4*oi+oj], seeded=True)
                del active[out]

    for i, j in ((2, 0), (2, 2)):
        tile(i, j)
    for j in range(4):
        finish(1, j, [0, 1, 2, 3], 1, 2, outputs[4+j])
    for j in range(1, 4):
        finish(0, j, [0, 1, 2, 3], 1, j+1, j+1)
    emit("mul", 1, a(0, 3), b(3, 0))
    emit("add", 1, 1, parked)
    return "\n".join([
        ",".join(map(str, inputs)),
        *(f"{op} {','.join(map(str, args))}" for op, args in ops),
        ",".join(map(str, outputs)),
    ]) + "\n"


def inspect(ir):
    inputs, ops, outputs = mm._parse(ir)
    memory = {address: 0 for address in inputs}
    reads = []
    traces = []
    # Use disjoint bitsets of input monomials modulo two, matching Lean.
    linear = {address: 1 << k for k, address in enumerate(inputs)}
    for step, (op, (dst, *srcs)) in enumerate(ops, 1):
        incoming = tuple(memory[a] for a in srcs)
        traces.append(incoming)
        reads.extend((step, op, a, q.bit_count())
                     for a, q in zip(srcs, incoming) if a > 4 and q)
        if op == "mul":
            x, y = srcs
            assert not any(incoming)
            left = [i for i in range(32) if linear[x] >> i & 1]
            right = [j for j in range(32) if linear[y] >> j & 1]
            q = 0
            for i in left:
                for j in right:
                    if i != j:
                        q ^= 1 << (32 * min(i,j) + max(i,j))
            assert q != 0
            memory[dst] = q
            linear[dst] = 0
        else:
            x, y = srcs
            memory[dst] = incoming[0] ^ incoming[1]
            linear[dst] = linear[x] ^ linear[y]
    live = set(outputs)
    essential = 0
    for (op, (dst, *srcs)), incoming in zip(reversed(ops), reversed(traces)):
        if dst in live:
            live.remove(dst)
            if op == "mul":
                essential += 1
            elif incoming[0] ^ incoming[1]:
                live.update(a for a, q in zip(srcs, incoming) if q)
    writes = {address: max(i for i, (_, args) in enumerate(ops, 1)
                           if args[0] == address) for address in outputs}
    seventh = sorted(writes.values())[6]
    assert all(a not in live for a in inputs)
    assert essential == sum(op == "mul" for op, _ in ops) == 62
    assert len(reads) == 1 and reads[0][0] > seventh
    step, _, address, support = reads[0]
    birth = max(i for i, (_, args) in enumerate(ops[:step-1], 1) if args[0] == address)
    assert birth == 5 and support == 3
    return (score_4x4(ir), sum(a > 4 for a in outputs), reads, essential,
            birth, seventh, {a: writes[a] for a in outputs if a <= 4})


if __name__ == "__main__":
    ir = build()
    print(find_order())
    print(inspect(ir))
    Path(__file__).with_name("hybrid_terminal.ir").write_text(ir)
