"""Replay the contracted payloads, typed residents and signature sites at one cut."""
from collections import Counter
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
ATTEMPTS = HERE.parents[1]

def peer(number, path):
    return next(ATTEMPTS.glob(f"attempt_{number:04d}_*")) / path

lib = run_path(str(peer(415, "work/site_quotient.py")))
replay, insert, reduce = (lib[name] for name in ("replay", "insert", "reduce"))
LINEAR = lib["LINEAR"]

def basis(values):
    b = {}
    for x in values:
        insert(b, x)
    return b

def escrow(states, ops, outputs, threshold, cut):
    live = set(outputs)
    essential = set()
    for i in reversed(range(len(ops))):
        op, dst, src = ops[i]
        if dst in live:
            live.remove(dst)
            if states[i+1][dst] > LINEAR:
                if op == "mul":
                    essential.add(i)
                else:
                    live.update(a for a in src if states[i][a] > LINEAR)
    dirs = {states[i][a] for i in essential for a in ops[i][2]} - {0}
    status = {x: ("resident" if any(a <= threshold and v == x
                                   for a, v in states[0].items()) else "cold")
              for x in dirs}
    paid, reserved, slow, restored, slow_after_cut = set(), set(), 0, 0, 0
    for i, (op, dst, src) in enumerate(ops):
        for x, before in status.items():
            after = any(a <= threshold and v == x for a, v in states[i+1].items())
            demand = i in essential and any(states[i][a] == x for a in src)
            if before == "lost" and demand:
                port = next(j for j, a in enumerate(src)
                            if states[i][a] == x and a > threshold)
                assert (i, port) not in paid
                paid.add((i, port))
                slow += 1
                slow_after_cut += i >= cut
                status[x] = "resident" if after else "cold"
            elif before == "lost" and after:
                assert dst <= threshold and states[i+1][dst] == x
                assert op in ("add", "sub") or op == "copy" and src[0] > threshold
                assert i not in reserved
                reserved.add(i)
                status[x] = "restored"
            elif before == "restored" and demand:
                restored += 1
                status[x] = "resident" if after else "lost"
            elif before in ("resident", "restored") and not after:
                status[x] = "lost"
            elif before == "cold" and after:
                status[x] = "resident"
    assert restored <= len(reserved)
    return slow, slow_after_cut, restored, len(reserved)


def audit(path):
    cost, states, ops, outputs = replay(path)
    pure_after = {}
    for cut in reversed(range(len(ops))):
        tail = pure_after.copy()
        for a in ops[cut][2]:
            if states[cut][a] <= LINEAR:
                insert(pure_after, states[cut][a])
        if len(pure_after) == 32:
            break
    assert len(tail) < 32
    bad = next(i for i in range(32) if reduce(tail, 1 << i))
    bit = reduce(tail, 1 << bad).bit_length() - 1
    dual = sum(((reduce(tail, 1 << i) >> bit) & 1) << i for i in range(32))
    pivot_var = (dual & -dual).bit_length() - 1
    if pivot_var < 16:
        k = pivot_var % 4
        coords = [16 + 4*k+j for j in range(4)]
    else:
        k = (pivot_var-16) // 4
        coords = [4*i+k for i in range(4)]
    def apply(v):
        lin = v & LINEAR
        return (lin & dual).bit_count() & 1

    def project(v):
        out = v & LINEAR
        for ci, j in enumerate(coords):
            value = sum(((v >> (32 + 32*min(i,j) + max(i,j))) & 1)
                        for i in range(32) if i != j and dual >> i & 1)
            out |= (value & 1) << (32+ci)
        return out

    post = ops[cut:]
    op0, dst0, src0 = post[0]
    for i in range(cut + 1, len(ops)):
        op, dst, sources = ops[i]
        assert all(not apply(states[i][a]) for a in sources if states[i][a] <= LINEAR)
        if op == "mul":
            assert project(states[i+1][dst]) == 0

    # Each address in need represents its cut version, before its first write.
    need, written = set(), set()
    for _, dst, sources in post:
        need.update(a for a in sources if a not in written)
        written.add(dst)
    permanent = set(outputs) - written
    live = need | permanent
    seed = project(states[cut+1][dst0]) if op0 == "mul" else 0
    assert len(basis([project(states[cut][a]) for a in live] + [seed])) == 36

    sites, values, observations = [], [], []
    cheap = basis(project(states[cut][a]) for a in live if a <= 25)

    # Compound each paid site's payload with its independently calculated
    # observation-column signature. The only free product is the pivot.
    shadow = {}
    def read(i, a):
        if a <= 25:
            return shadow.get(a, 0)
        sites.append((i, a))
        values.append(states[i][a])
        return 0

    for i, (op, dst, sources) in enumerate(post, cut):
        free = 0
        for a in sources:
            sh = read(i, a)
            free ^= sh
            if states[i][a] <= LINEAR:
                observations.append(project(states[i][a]) ^ sh)
        if dst <= 25:
            shadow[dst] = project(states[i+1][dst]) if op == "mul" else free
    for a in outputs:
        observations.append(project(states[-1][a]) ^ read(len(ops), a))
    signatures = lib["backward_signatures"](states, ops, outputs, cut, 25)
    assert len(signatures) == len(sites)
    residual = [reduce(cheap, obs) for obs in observations]
    for j, value in enumerate(residual):
        check = 0
        for sig, payload in zip(signatures, values):
            if sig >> j & 1:
                check ^= reduce(cheap, project(payload))
        assert check == value
    band = lambda a: sum(a > k for k in (4, 9, 16, 25))
    def count_addrs(addrs):
        n = Counter(map(band, addrs))
        return tuple(n[i] for i in range(5))
    resident_quad = {a for a in need if states[cut][a] > LINEAR}
    qreads = count_addrs(a for i, (_, _, sources) in enumerate(ops)
                         for a in sources if states[i][a] > LINEAR)
    qpre = count_addrs(a for i, (_, _, sources) in enumerate(ops[:cut])
                       for a in sources if states[i][a] > LINEAR)
    assert len(resident_quad) + len(permanent) >= 3
    paid_quad = Counter(sig for sig, v in zip(signatures, values) if v > LINEAR)
    pairs = sum(n // 2 for n in paid_quad.values())
    print(path.name, f"cost={cost} cut={cut} live={len(live)} pivot={op0}",
          f"P={count_addrs(permanent)} Z={count_addrs(resident_quad)} X={count_addrs(src0)}",
          f"Qpre={qpre} Q={qreads}",
          f"cheap_live={sum(a <= 25 for a in live)} cheap_rank={len(cheap)} paid={len(sites)} projected_rank={len(basis(residual))}",
          f"signature_rank={len(basis(signatures))} equal_quad_pairs={pairs}",
          f"escrow4={escrow(states, ops, outputs, 4, cut)}",
          f"escrow16={escrow(states, ops, outputs, 16, cut)}",
          f"escrow25={escrow(states, ops, outputs, 25, cut)}")

if __name__ == "__main__":
    for path in (HERE.parent / "candidate/best_4x4.ir",
                 peer(415, "work/high_quadratic_graft.ir"),
                 peer(415, "work/duplicate_signatures.ir"),
                 peer(112, "work/best_r25.ir"),
                 peer(412, "work/colored-no-slow-None-None-None--1.ir")):
        audit(path)
