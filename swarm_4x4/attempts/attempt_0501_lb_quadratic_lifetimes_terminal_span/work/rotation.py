"""Matched single-read version rotations at two width-35 cuts."""
from collections import Counter
from dataclasses import dataclass
from heapq import heappop, heappush
from pathlib import Path

from corridor import ROWS, WORK, build, rank
from trace_ports import bits
from matmul import score_4x4
from matmul.matmul import _parse


@dataclass(frozen=True)
class Control:
    branch: str
    origin: int
    discard: int
    early: int
    late: int
    old: int
    new: int
    double: bool = False


def replace_version(ops, writer, old_addr, new_addr):
    converted = ops.copy()
    for i in range(writer, len(converted)):
        op, raw = converted[i].split()
        dest, *sources = map(int, raw.split(","))
        if i == writer:
            assert dest == old_addr
            dest = new_addr
        else:
            sources = [new_addr if a == old_addr else a for a in sources]
        converted[i] = f"{op} " + ",".join(map(str, [dest, *sources]))
        if i > writer and dest == old_addr:
            break
    return converted


def controls():
    header, *base, exit_line = (WORK.parent / "candidate/best_4x4.ir").read_text().splitlines()
    assert base[:5] == ["mul 40,1,3", "mul 25,1,2", "mul 15,1,7", "mul 16,1,4", "copy 1,5"]
    # Both traces select the A[1,0] B[0,0] coefficient at original homes 4 and 1.
    # The retention branch reads the copied carrier in the window.
    carry = replace_version(base, 3, 16, 60)
    ret = [*base[:4], "copy 60,16", "copy 16,3", "copy 60,60", *carry[4:]]
    # The recomputation branch reads the fresh product in the suffix.
    # An alias gives the evicted linear version exactly one physical read.
    rec = ["mul 16,1,4", "copy 16,3", *base[:3], "copy 61,1", "mul 60,61,4", *carry[4:]]
    for fixture, ops in [(Control("retention", 4, 6, 6, 7, 5, 7), ret),
                         (Control("recomputation", 1, 2, 6, 7, 6, 7), rec)]:
        path = WORK / f"rotation_{fixture.branch}.ir"
        path.write_text("\n".join([header, *ops, exit_line]) + "\n")
        yield fixture, path
        double = Control(fixture.branch, fixture.origin, fixture.discard, fixture.early,
                         8, fixture.old, fixture.new, True)
        double_path = path.with_name(path.stem + "_double.ir")
        double_path.write_text("\n".join([header, *ops[:7], "copy 60,60",
                                          *ops[7:], exit_line]) + "\n")
        yield double, double_path


def color(path, control, high):
    """Minimize real read cost with exact per-tier and cut-band capacities."""
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import lil_matrix

    inputs, instructions, outputs = _parse(path.read_text())
    mem = dict(zip(inputs, range(len(inputs))))
    birth = [0]*len(inputs)
    last = birth.copy()
    reads = birth.copy()
    ssa = []
    live_cuts = []
    for t, (op, (dst, *src)) in enumerate(instructions, 1):
        if op != "copy" and len(src) == 1:
            src.insert(0, dst)
        operands = [mem[a] for a in src]
        for v in operands:
            last[v] = 2*t-1
            reads[v] += 1
        v = len(birth)
        birth.append(2*t)
        last.append(2*t)
        reads.append(0)
        mem[dst] = v
        ssa.append((op, v, operands))
        if t in (control.early, control.late):
            live_cuts.append((t, tuple(mem.values())))
    exits = [mem[a] for a in outputs]
    for v in exits:
        last[v] = 2*len(ssa)+1
        reads[v] += 1
    n, tiers = len(birth), 7
    times = sorted(set(birth))
    capacities = list(range(1, 2*tiers, 2))
    cap_bands = [(5, 10), (4, 19)] if control.double else [(5, 10)]
    matrix = lil_matrix((n + len(times)*tiers + 2*len(cap_bands), n*tiers))
    for v in range(n):
        for band in range(tiers):
            column = v*tiers+band
            matrix[v,column] = 1
            for k,t in enumerate(times):
                if birth[v] <= t <= last[v]:
                    matrix[n+k*tiers+band,column] = 1
    for k, (t, values) in enumerate(live_cuts):
        relevant = [v for v in values if last[v] > 2*t]
        assert len(relevant) == 35
        for i, (band, _) in enumerate(cap_bands):
            for v in relevant:
                matrix[n+len(times)*tiers+k*len(cap_bands)+i,
                       v*tiers+band:(v+1)*tiers] = 1
    upper = np.ones(n*tiers)
    rotations = [control.old, control.new] + ([control.late] if control.double else [])
    for step in rotations:
        v = ssa[step-1][1]
        if control.double:
            upper[v*tiers:v*tiers+4] = 0
            upper[v*tiers+5:(v+1)*tiers] = 0
        elif high:
            upper[v*tiers:v*tiers+5] = 0
        else:
            upper[v*tiers+5:(v+1)*tiers] = 0
    cut_counts = [count for _, count in cap_bands]*2
    limits = LinearConstraint(matrix.tocsc(), [1]*n + [0]*(len(times)*tiers) + cut_counts,
                              [1]*n + capacities*len(times) + cut_counts)
    result = milp(np.outer(reads, np.arange(1, tiers+1)).ravel(),
                  integrality=np.ones(n*tiers), bounds=Bounds(0, upper),
                  constraints=limits, options={"time_limit": 20, "mip_rel_gap": 0})
    if not result.success:
        raise RuntimeError(result.message)
    assignment = np.argmax(result.x.reshape(n, tiers), axis=1)
    available = [list(range(t*t+1, (t+1)*(t+1)+1)) for t in range(tiers)]
    active = [[] for _ in available]
    addresses = []
    for v, tier in enumerate(assignment):
        while active[tier] and active[tier][0][0] < birth[v]:
            _, a = heappop(active[tier])
            heappush(available[tier], a)
        a = heappop(available[tier])
        heappush(active[tier], (last[v], a))
        addresses.append(a)

    # Address coloring may give an unread write an unrelated free cell.
    # Put the dead intervening copy at the discarded producer's address to
    # preserve the physical overwrite used to define the partition.
    discarded = ssa[control.origin-1][1]
    overwrite = ssa[control.discard-1][1]
    at_discard = 2*control.discard
    if not any(v != overwrite and addresses[v] == addresses[discarded]
               and birth[v] <= at_discard <= last[v] for v in range(n)):
        addresses[overwrite] = addresses[discarded]

    def render(values):
        return ",".join(str(addresses[v]) for v in values)
    colored = "\n".join([render(range(len(inputs))),
                         *(f"{op} {render([v, *args])}" for op, v, args in ssa),
                         render(exits)]) + "\n"
    assert score_4x4(colored) == round(result.fun) == round(result.mip_dual_bound)
    output = path.with_name(path.stem + ("_high" if high else "_cheap") + ".ir")
    output.write_text(colored)
    return output


def test(path, c, high):
    score, memory, args, kind, dst, quad, outputs, linear = build(path, with_linear=True)
    # Compare the same coefficient under both address allocations.
    variables = [1, 4]
    base_inputs = (WORK.parent / "candidate/best_4x4.ir").read_text().splitlines()[0].split(",")
    i, j = sorted(base_inputs.index(str(home)) for home in variables)
    bit = 1 << (32*i+j)
    out, = [v for v in outputs if quad[v] & bit]
    assert quad[c.origin] == bit and c.origin not in memory[c.discard].values()
    pending, demanded = {out}, set()
    for t in reversed(args):
        if t <= c.discard:
            break
        if t in pending and kind[t] != "mul":
            demanded.add(t)
            pending.remove(t)
            for v, _ in args[t]:
                pending.symmetric_difference_update([v])
    retained = [v for v in pending if v <= c.discard and quad[v] & bit]
    fresh = [v for v in pending if v > c.discard and quad[v] & bit]
    assert (len(retained)+len(fresh)) % 2 == 1
    if c.branch == "retention":
        assert retained == [c.old] and not fresh and c.new in demanded
    else:
        assert not retained and fresh == [c.new] and kind[c.new] == "mul"
    end = len(memory)
    events = [(t,s,a,v) for t,rs in args.items() for s,(v,a) in enumerate(rs)]
    events.extend((end,s,dst[v],v) for s,v in enumerate(outputs))
    multiplicity = Counter(e[3] for e in events)
    assert multiplicity[c.old] == multiplicity[c.new] == 1
    older, = [e for e in events if e[3] == c.old]
    newer, = [e for e in events if e[3] == c.new]
    final = newer
    if c.double:
        final, = [e for e in events if e[3] == c.late]
        assert 16 < older[2] <= 25 and 16 < newer[2] <= 25 and 16 < final[2] <= 25
        assert c.early < older[0] < newer[0] <= c.late < final[0]
    else:
        assert c.early < older[0] <= c.late < newer[0]
        assert (older[2] > 25) == (newer[2] > 25) == high

    def ports(cut):
        seen = set()
        selected = set()
        for e in events:
            t, _, a, v = e
            if t > cut and memory[cut].get(a) == v and a not in seen:
                selected.add(e)
                seen.add(a)
        return selected

    one, two = ports(c.early), ports(c.late)
    assert len(one) == len(two) == 35
    assert older in one - two and final in two - one
    assert all(e == older or e[2] <= 25 for e in one-two)
    assert all(e == final or e[2] <= 25 for e in two-one)
    # A separator on B[0,0] is zero on the late pure-read span.
    # The four independent output contractions share the cut with the
    # surviving linear span. At most one projected suffix multiply remains.
    def contracted(q):
        value = 0
        for monomial in bits(q):
            u, v = divmod(monomial,32)
            if u == 16:
                value ^= 1 << v
            if v == 16:
                value ^= 1 << u
        return value << 32

    output_targets = [contracted(quad[v]) for v in outputs]
    assert rank(output_targets) == 4
    pure = []
    for cut, ports_at_cut in [(c.early, one), (c.late, two)]:
        directions = [linear[v] for t, _, _, v in events
                      if cut < t < end and not quad[v]]
        pure.append(rank(directions))
        seeds = [contraction for t in args if t > cut and kind[t] == "mul"
                 if (contraction := contracted(quad[t]))]
        assert len(seeds) == int(pure[-1] == 32)
        generators = seeds + [linear[v] | contracted(quad[v])
                              for _, _, _, v in ports_at_cut]
        assert rank(generators) == rank([*generators, *directions, *output_targets])
        assert rank([*directions, *output_targets]) - len(seeds) == 35
    one_hi = {e for e in one if e[2] > 25}
    two_hi = {e for e in two if e[2] > 25}
    assert len(one_hi) == len(two_hi) == 10
    merged = len(one_hi | two_hi)
    assert merged == 10+int(high)
    one16 = {e for e in one if e[2] > 16}
    two16 = {e for e in two if e[2] > 16}
    merged16 = len(one16 | two16)
    assert len(one16) == len(two16) == 19
    alone = sum(r[11] >= 19 and r[12] >= 10 for r in ROWS)
    paired = sum(r[11] >= merged16 and r[12] >= merged for r in ROWS)
    focus = older if c.branch == "retention" else newer
    producer = args[c.new] if c.branch == "recomputation" else []
    if c.double:
        late16 = {e for e in two if e[2] > 16}
        mid16 = {e for e in events if c.early < e[0] <= c.late and e[2] > 16}
        assert len(late16) == 19 and mid16 == {older,newer}
        assert len(late16 | mid16) == 21 and merged == 10
        assert sum(r[11] >= 21 and r[12] >= merged for r in ROWS) == 0
        print(f"{path.stem}: score={score} cuts={c.early}/{c.late} pure={tuple(pure)} "
              f"rotate={older}->{newer}->{final} R25=10 R16=19+2 rows=21->0/21", flush=True)
        return
    assert merged16 == 19 + int(high)
    print(f"{path.stem}: score={score} cuts={c.early}/{c.late} pure={tuple(pure)} "
          f"rotate={older}->{newer} charge={focus} producer={producer} "
          f"R25=10/10->{merged} R16=19/19->{merged16} rows={alone}->{paired}/21", flush=True)


if __name__ == "__main__":
    for control, source in controls():
        for high in ((False,) if control.double else (True,False)):
            test(color(source,control,high),control,high)
