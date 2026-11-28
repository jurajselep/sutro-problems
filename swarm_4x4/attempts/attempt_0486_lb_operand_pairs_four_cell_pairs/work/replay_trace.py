"""Check the event-level embedding on the incumbent and mixed trace controls."""
from pathlib import Path

from matmul import matmul as mm
from four_cell_matching import matching


def wedge(x, y):
    result = 0
    for i in range(32):
        if y >> i & 1:
            result ^= (x & ((1 << i)-1)) << (i*(i-1)//2)
        if x >> i & 1:
            result ^= (y & ((1 << i)-1)) << (i*(i-1)//2)
    return result


def trace(ir):
    inputs, program, outputs = mm._parse(ir)
    mem = {a: (1 << i, 0) for i, a in enumerate(inputs)}
    initial = dict(mem)
    steps = []
    for op, (dst, *srcs) in program:
        values = [mem[s] for s in srcs]
        if op == "copy":
            value = values[0]
        elif op == "mul":
            assert all(q == 0 for _, q in values)
            value = (0, wedge(values[0][0], values[1][0]))
        else:
            value = tuple(x ^ y for x, y in zip(*values))
        steps.append((op, dst, srcs, values, value))
        mem[dst] = value
    live = set(outputs)
    essential = set()
    for i, (op, dst, srcs, values, (_, q)) in reversed(list(enumerate(steps))):
        if dst not in live:
            continue
        live.remove(dst)
        if op == "mul":
            if q:
                essential.add(i)
        elif q:
            live.update(s for s, (_, qs) in zip(srcs, values) if qs)
    return initial, steps, essential


def replay(ir, use_masks):
    initial, steps, essential = trace(ir)
    offers = {}
    reservations = []
    n0 = m4 = cancel = mixed = mask_only_ports = 0
    span = {0}

    def offer(value, event):
        if value:
            offers.setdefault(value, set()).add(event)

    for addr, (linear, _) in initial.items():
        if addr <= 4:
            offer(linear, ("initial", addr))
    for i, (op, dst, srcs, values, (linear, quad)) in enumerate(steps):
        for l, q in values:
            assert q == 0 or l in span
        pure = [j for j, (_, q) in enumerate(values) if q == 0]
        reads = [("read", i, j) for j in pure]
        if op == "mul":
            m4 += sum(srcs[j] > 4 for j in pure)
            if i in essential:
                for j in pure:
                    if srcs[j] > 4:
                        offer(values[j][0], reads[j])
                    else:
                        supplied = offers[values[j][0]]
                        mask_only_ports += all(event[0] == "mask" for event in supplied)
        else:
            n0 += len(pure)
            if op == "copy":
                if dst <= 4 and srcs[0] > 4 and pure:
                    offer(linear, reads[0])
            elif len(pure) == 2:
                reservations.append([reads[0]])
                if dst <= 4:
                    offer(linear, reads[1])
            elif pure:
                reservations.append(reads)
                mixed += 1
                injected = values[pure[0]][0]
                span |= {v ^ injected for v in span}
            elif quad == 0:
                slots = [("read", i, j) for j, addr in enumerate(srcs) if addr > 1]
                cancel += len(slots)
                if dst <= 4 and linear:
                    assert slots and linear in span
                    for supply in ([("mask", linear)] if use_masks else slots):
                        offer(linear, supply)
        assert quad == 0 or linear in span

    demands = {linear for i in essential for linear, _ in steps[i][3]}
    edges = [offers[d] for d in sorted(demands)] + reservations
    assert matching(edges) == 0
    distinct_masks = {e for opts in edges for e in opts if e[0] == "mask"}
    assert len(distinct_masks) <= len(span)-1 <= 2**mixed-1
    assert len(edges) <= 4 + m4 + n0 + (2**mixed-1 if use_masks else cancel)
    return dict(cost=mm.score_4x4(ir), products=len(essential), distinct=len(demands),
                reservations=len(reservations), slow_products=m4, pure_nonproducts=n0,
                mixed=mixed, cancellation_reads=cancel, used_mask_labels=len(distinct_masks),
                mask_only_ports=mask_only_ports)


def main():
    source = Path(__file__).resolve().parents[1] / "candidate/best_4x4.ir"
    ir = source.read_text()
    first, *rest = ir.splitlines()
    prefix = ["copy 50,1", "mul 51,1,3", "add 52,51,8", "sub 1,52,51",
              "sub 1,52,51", "copy 1,50"]
    first_demand = rest.index("mul 4,1,8")
    live = [first, *prefix[:3], *prefix[-1:], *rest[:first_demand],
            "copy 54,2", "sub 2,52,51", "mul 4,1,2", "copy 2,54",
            *rest[first_demand+1:]]
    controls = {
        "incumbent": ir,
        "duplicate cancellation": "\n".join([first, *prefix, *rest]),
        "two injections": "\n".join([first, *prefix[:-1], "add 53,52,9",
                                      "sub 1,53,51", "sub 1,53,52", "copy 1,50", *rest]),
        "live cancellation": "\n".join(live),
    }
    for title, text in controls.items():
        raw = replay(text, False)
        masks = replay(text, True)
        print(title, masks)
        assert raw["cost"] == masks["cost"]
        if title == "live cancellation":
            assert masks["mask_only_ports"] == 1


if __name__ == "__main__":
    main()
