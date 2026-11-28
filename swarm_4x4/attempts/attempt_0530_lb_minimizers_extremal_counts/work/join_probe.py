"""Replay the same archived ports against residency, cut and graph constraints."""

from ast import literal_eval
import importlib.util
import json
from pathlib import Path
import runpy

from z3 import If, Ints, Or, Solver, sat, unsat

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
PEER, = ATTEMPTS.glob("attempt_0513_*")
spec = importlib.util.spec_from_file_location("residency_probe", PEER / "work/probe.py")
peer = importlib.util.module_from_spec(spec)
spec.loader.exec_module(peer)
counts = runpy.run_path(str(next(ATTEMPTS.glob("attempt_0439_*/work/peer_arithmetic.py"))))
r16, r25, clean, mixed, add_slots, leaves, surplus = Ints(
    "r16 r25 clean mixed add_slots leaves surplus"
)
c, n0, n1, n4, m, q, t, p, q1, e, r, d, _, _, distinct = counts["vs"]
supply = 4 + m + n0
base = [v >= 0 for v in (*counts["vs"], r16, r25, clean, mixed, add_slots, leaves, surplus)]
base += [v for k, v in counts["constraints"].items() if k not in {
    "new", "hcap", "overlap"
}]
base += [
    r16 >= 20, r25 == 10,
    n1+n4+m+q+t+p+q1+e+r+r16+r25 <= 417,
    Or(q >= 3, 96 <= 3*n4+m+q+2*If(q >= 1, q-1, 0)),
    32 <= clean + add_slots, add_slots <= n0, (add_slots+mixed) % 2 == 0,
    485+5*clean <= 4*distinct+8*p,
    2*distinct+add_slots+mixed <= 2*(supply+d),
]
for injections in range(8):
    base.append(Or(mixed != injections,
                   2*distinct+add_slots+mixed <= 2*(supply+2**injections-1)))

# Read the profiles used by the candidate theorem.
source = (WORK.parent / "candidate/lean/Matmul4x4/Proofs/Cap448Physical.lean").read_text()
profiles = literal_eval(source.split("def joinedProfiles", 1)[1].split(":=", 1)[1].split("private def", 1)[0].strip())
counter_vars = (c, n0, n1, n4, m, q, t, p, q1, e, r, r16, r25, d)


def profile_constraints(profile):
    products, frequent, directions, branch, zero, high, near = profile
    return [
        p == products, c == frequent, distinct == directions,
        2*distinct <= 2*p+leaves+zero, leaves <= distinct,
        480+2*high+near+2*branch+c+8*zero <= 4*distinct+8*p,
        surplus <= high+near,
        Or(surplus >= 1, 960+2*leaves <= 8*distinct+16*p),
    ]


def solve(profile, extra=()):
    solver = Solver()
    solver.add(*base, *profile_constraints(profile), *extra)
    result = solver.check()
    assert result in (sat, unsat), result
    return ({str(v): solver.model().eval(v).as_long()
             for v in (*counter_vars, distinct, leaves, surplus, clean, mixed, add_slots)}
            if result == sat else None)


def last_full_cut(record, witness):
    linear = {address: 1 << bit for bit, address in enumerate(record["inputs"])}
    rank = dict.fromkeys(record["inputs"], 0)
    pure_ports = []
    for (op, _, addresses, *_), dest, new_rank in zip(
        record["events"], witness["writes"], witness["ranks"], strict=True
    ):
        values = [linear[a] for a in addresses]
        pure_ports.append([value for a, value in zip(addresses, values) if rank[a] == 0])
        linear[dest] = (0 if op == "mul" else
                        values[0] if op == "copy" else values[0] ^ values[1])
        rank[dest] = new_rank
    basis = {}
    for cut in reversed(range(len(pure_ports))):
        for value in pure_ports[cut]:
            while value:
                bit = value.bit_length() - 1
                if bit not in basis:
                    basis[bit] = value
                    break
                value ^= basis[bit]
        if len(basis) == 32:
            return cut
    return None


def cut_metrics(record, witness, cut):
    live = set(record["exits"])
    for (_, _, addresses, *_), dest in reversed(
        list(zip(record["events"], witness["writes"], strict=True))[cut:]
    ):
        live.discard(dest)
        live.update(addresses)
    earlier_high_reads = sum(a > 25 for _, _, addresses, *_ in record["events"][:cut]
                             for a in addresses)
    return len(live), earlier_high_reads


def main():
    aggregate = []
    for profile in profiles:
        unrestricted = solve(profile)
        rank32 = solve(profile, [surplus == 0])
        assert unrestricted and rank32 is None
        aggregate.append({"profile": profile, "witness": unrestricted, "rank32": rank32})
    records = json.loads(peer.SOURCE.read_text())["paths"]
    witnesses = {}
    for name in ("free-typed-strict-cross2.json", "free-typed-strict-cross2-hint.json"):
        result = json.loads((PEER / "work" / name).read_text())
        witnesses.update({int(i): w for i, w in result.items()
                          if w["status"] in ("FEASIBLE", "OPTIMAL")})
    archive = []
    assert len(witnesses) == len(records) == 21
    for i, record in enumerate(records):
        witness = witnesses[i]
        peer.replay(record, witness, "free", typed=True, strict=True)
        pins = [var == value for var, value in zip(counter_vars, record["row"], strict=True)]
        admitted = [profile for profile in profiles if solve(profile, pins)]
        cut = last_full_cut(record, witness)
        width, prefix = cut_metrics(record, witness, cut) if cut is not None else (None, None)
        archive.append(dict(index=i, row=record["row"], profiles=admitted, cut=cut,
                            width=width, prefix_high=prefix,
                            survives=bool(admitted and cut is not None and width >= 35 and prefix == 0)))
    print("aggregate profiles admitting surplus:", len(aggregate))
    print("aggregate profiles with all images rank 32: 0")
    print("archive paths with compatible aggregate profile:", sum(bool(x["profiles"]) for x in archive))
    print("archive paths with full pure-read suffix:", sum(x["cut"] is not None for x in archive))
    print("archive paths surviving conjunction:", sum(x["survives"] for x in archive))
    (WORK / "join_probe.json").write_text(json.dumps(dict(aggregate=aggregate, archive=archive), indent=2))


if __name__ == "__main__":
    main()
