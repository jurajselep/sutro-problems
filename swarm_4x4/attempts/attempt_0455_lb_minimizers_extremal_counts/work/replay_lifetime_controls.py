"""Peer 0441 fixture replay with peer 0438's output-demand scan at each cut."""
from hashlib import sha256
from pathlib import Path
import sys

sys.dont_write_bytecode = True
WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parent.parent
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0159_*/work"))))
from trace_ports import bits, build, insert

header, *ops, exit_line = (WORK.parent / "candidate/best_4x4.ir").read_text().splitlines()
row_path = next(ATTEMPTS.glob("attempt_0250_*/work/minimum-rows.log"))
row_lines = row_path.read_text().splitlines()[4:]
rows = [tuple(map(int, line.split())) for line in row_lines]
assert len(rows) == 21 and all(row[11:13] == (20, 10) for row in rows)


def basis(values):
    pivots = {}
    for value in values:
        insert(pivots, value)
    return pivots


def annihilator(pivots):
    missing, = (i for i in range(1, 33) if i not in pivots)
    dual = 1 << (missing - 1)
    for i, row in sorted(pivots.items()):
        if (dual & row).bit_count() % 2:
            dual ^= 1 << (i - 1)
    assert all((dual & row).bit_count() % 2 == 0 for row in pivots.values())
    return dual


def contraction(dual, quadratic):
    result = 0
    for monomial in bits(quadratic):
        i, j = divmod(monomial, 32)
        if dual >> i & 1:
            result ^= 1 << j
        if dual >> j & 1:
            result ^= 1 << i
    return result


def probe(name, code, discard, homes=(1, 2), origin=1, expected=None,
          inputs=header, exits=exit_line):
    path = WORK / (name + ".ir")
    path.write_text("\n".join([inputs, *code, exits]) + "\n")
    score, states, args, kinds, destinations, q, outputs, lin = build(path, with_linear=True)
    end = len(states)
    events = [(t, slot, a, v) for t, reads in args.items()
              for slot, (v, a) in enumerate(reads)]
    events += [(end, slot, int(a), v)
               for slot, (a, v) in enumerate(zip(exits.split(","), outputs))]
    i, j = sorted(inputs.split(",").index(str(home)) for home in homes)
    bit = 1 << (32 * i + j)
    out, = [v for v in outputs if q[v] & bit]
    assert q[origin] == bit and origin not in states[discard].values()
    assert [v for v in states[origin].values() if q[v] & bit] == [origin]
    demand, consumers = {out}, {end}
    for t in reversed(args):
        if t <= discard:
            break
        if t in demand and kinds[t] != "mul":
            consumers.add(t)
            demand.remove(t)
            for v, _ in args[t]:
                demand.symmetric_difference_update([v])
    retained = sorted(v for v in demand if v <= discard and q[v] & bit)
    fresh = sorted(v for v in demand if v > discard and q[v] & bit)
    assert (len(retained) + len(fresh)) % 2 == 1
    branch = "retention" if len(retained) % 2 else "recomputation"
    if expected is not None:
        assert branch == expected
    assert all(kinds[v] == "mul" for v in fresh)
    selected = retained if branch == "retention" else fresh
    value_reads = {next(e for e in events if e[0] > discard and e[3] == v
                        and e[0] in consumers) for v in selected}
    producer_reads = {e for e in events if branch == "recomputation" and e[0] in fresh}
    charges = value_reads | producer_reads

    pure = [set() for _ in states]
    for t in reversed(args):
        pure[t-1] = pure[t] | {lin[v] for v, _ in args[t] if q[v] == 0}
    pure_bases = [basis(reads) for reads in pure]
    anchor = max(i for i, b in enumerate(pure_bases) if len(b) == 32)
    print(f"{name}: score={score} discard={discard} anchor={anchor} branch={branch} "
          f"retained={retained} fresh={fresh} charge={sorted(charges)}", flush=True)
    if len(pure_bases[anchor+1]) != 31:
        print("  skipped: first loss is greater than one")
        return
    dual = annihilator(pure_bases[anchor+1])
    unit = (dual & -dual).bit_length() - 1
    print(f"  separator inputs={list(bits(dual))}")
    coords = ([16 + 4 * (unit % 4) + t for t in range(4)] if unit < 16
              else [4 * t + (unit - 16) // 4 for t in range(4)])

    def projected_quad(v):
        value = contraction(dual, q[v])
        return sum(((value >> k) & 1) << (32 + t) for t, k in enumerate(coords))

    def projected(v):
        return lin[v] | projected_quad(v)

    assert all(not projected(t) for t in args if t > anchor + 1 and kinds[t] == "mul")
    observations = [projected_quad(v) for v in outputs]
    assert len(basis(observations)) == 4
    # At the anchor there is one possible seed. Afterward there are none
    # while the rank-31 pure-read span and its annihilator stay constant.
    for cut in range(anchor, len(states)):
        if cut < discard:
            continue
        if cut > anchor and len(pure_bases[cut]) != 31:
            break
        ports = {}
        for event in events:
            t, _, a, v = event
            if t > cut and states[cut].get(a) == v:
                ports.setdefault(v, event)
        # Address-indexed backward demand. Match the returned positions
        # to physical SSA versions in the forward symbolic trace.
        demanded = {int(a): end for a in exits.split(",")}
        for t in reversed(args):
            if t <= cut:
                break
            if destinations[t] in demanded:
                del demanded[destinations[t]]
                for _, address in args[t]:
                    demanded[address] = max(demanded.get(address, t), t)
        for address, t in demanded.items():
            version = states[cut][address]
            assert version in ports
            assert any(e[0] == t and e[2:] == (address, version) for e in events)
        head = cut + 1
        seed = [projected(head)] if cut == anchor and kinds[head] == "mul" else []
        generators = [*seed, *(projected(v) for v in ports)]
        targets = [*pure[cut], *observations]
        assert len(basis([*generators, *targets])) == len(basis(generators))
        width = len(basis([*seed, *targets])) - len(basis(seed))
        assert width >= 35
        # Omit a physical read of the charged cut version only if the omitted
        # projected value is generated by the remaining cut ports and seed.
        omitted = None
        for e in sorted(value_reads):
            v = e[3]
            if v not in ports:
                continue
            rest = [*seed, *(projected(w) for w in ports if w != v)]
            if len(basis([*rest, projected(v)])) == len(basis(rest)):
                omitted = e
                break

        def floors(extra):
            return {s: width - s + extra + sum(
                e[2] > s and e not in ports.values() and
                (omitted is None or e[3] != omitted[3]) for e in charges) for s in (16, 25)}

        ordinary = {s: width - s + sum(e[2] > s and e not in ports.values()
                                       for e in charges) for s in (16, 25)}
        refined = floors(1) if omitted is not None else ordinary
        for s in refined:
            assert refined[s] <= sum(e[2] > s for e in events)
        survived = lambda floor: sum(row[11] >= floor[16] and row[12] >= floor[25]
                                     for row in rows)
        if cut == anchor or omitted is not None:
            print(f"  cut={cut} pure={len(pure_bases[cut])} width={width} actual={len(ports)} "
                  f"omitted={omitted} zero={None if omitted is None else projected(omitted[3]) == 0} "
                  f"ordinary={ordinary} refined={refined} "
                  f"rows={survived(ordinary)}->{survived(refined)}/21")
        if omitted is not None:
            read, _, address, version = omitted
            assert states[cut][address] == version and demanded[address] >= read
            print(f"  demanded cut version: address={address} version={version} "
                  f"last-step={demanded[address]}")
            return refined[25]
    return None


if __name__ == "__main__":
    print("minimum rows:", len(rows), sha256(("\n".join(row_lines) + "\n").encode()).hexdigest())
    probe("relay_before_anchor", ["mul 16,1,2", ops[0], ops[2],
          "copy 25,16", "copy 16,3", "mul 41,5,3", ops[3], ops[4], *ops[6:]],
          5, expected="retention")
    probe("producer_before_anchor", ["mul 16,1,2", "copy 16,3", *ops],
          2, expected="recomputation")

    for addr in (41, 25):
        # Address 25 is live in the base trace, so exchange these homes.
        swapped = ops
        if addr == 25:
            swapped = [op.split(" ")[0] + " " + ",".join(
                {"41": "25", "25": "41"}.get(token, token)
                for token in op.split(" ")[1].split(",")) for op in ops]
        assert probe(f"retained_orthogonal_{addr}",
                     ["mul 16,5,3", f"copy {addr},16", "copy 16,3", *swapped[:5], *swapped[6:]],
                     3, homes=(5, 3), expected="retention") == 11
        assert probe(f"recomputed_orthogonal_{addr}",
                     ["mul 16,5,3", "copy 16,3", f"mul {addr},5,3", *swapped[:5], *swapped[6:]],
                     2, homes=(5, 3), expected="recomputation") == 11
    assert probe("recomputed_in_rank31", ["mul 16,5,3", "copy 16,3", *ops],
                 2, homes=(5, 3), expected="recomputation") == 11

    assert probe("recomputed_in_rank31_cheap", ["mul 16,5,3", "copy 16,3", *swapped],
                 2, homes=(5, 3), expected="recomputation") == 11

    # Fold a discarded coefficient into the first product of the same output.
    # The early partial sum replaces the corresponding later standalone term.
    folded_tail = ops[1:].copy()
    folded_tail.remove("mul 3,1,8")
    folded_tail[folded_tail.index("add 20,3,4")] = "copy 20,4"
    assert probe("retained_packed", ["mul 16,8,26", ops[0], "add 40,40,16",
                 "copy 16,3", *folded_tail], 4, homes=(8, 26), expected="retention") is None
    assert probe("recomputed_packed", ["mul 16,8,26", "copy 16,3", ops[0],
                 "mul 16,8,26", "add 40,40,16", *folded_tail], 2, homes=(8, 26),
                 expected="recomputation") is None

    def swap_input_addresses(line):
        return ",".join({"26": "5", "5": "26"}.get(a, a) for a in line.split(","))

    def swap_instruction_addresses(code):
        return [f"{op} {swap_input_addresses(addresses)}"
                for op, addresses in (line.split() for line in code)]

    packed = ["mul 16,8,26", "copy 16,3", ops[0], "mul 16,8,26",
              "add 40,40,16", *folded_tail]
    assert probe("recomputed_packed_cheap", swap_instruction_addresses(packed), 2,
                 homes=(8, 5), inputs=swap_input_addresses(header),
                 exits=swap_input_addresses(exit_line), expected="recomputation") is None

    separate_tail = ops.copy()
    separate_tail[separate_tail.index("mul 3,1,8")] = "copy 3,63"
    assert probe("retained_unpacked", ["mul 16,8,26", "copy 63,16", "copy 16,3",
                 *separate_tail], 3, homes=(8, 26), expected="retention") == 11
    assert probe("recomputed_unpacked", ["mul 16,8,26", "copy 16,3", "mul 63,8,26",
                 *separate_tail], 2, homes=(8, 26), expected="recomputation") == 12
    unpacked = ["mul 16,8,26", "copy 16,3", "mul 63,8,26", *separate_tail]
    assert probe("recomputed_unpacked_cheap", swap_instruction_addresses(unpacked), 2,
                 homes=(8, 5), inputs=swap_input_addresses(header),
                 exits=swap_input_addresses(exit_line), expected="recomputation") == 11
