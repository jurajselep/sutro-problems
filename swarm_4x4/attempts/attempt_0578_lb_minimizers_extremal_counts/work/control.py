"""Replay the physical cut, exact product liveness, and both joined quotas."""
from pathlib import Path
import runpy
import sys

from matmul.matmul import _parse

work = Path(__file__).resolve().parent
attempts = work.parents[1]
replay_module = runpy.run_path(str(next(attempts.glob("attempt_0541_*/work/ir_replay.py"))))
deadline_module = runpy.run_path(str(next(attempts.glob("attempt_0559_*/work/probe.py"))))
replay, add, LINEAR = (replay_module[k] for k in ("replay", "add", "LINEAR"))
deadline, nullspace = (deadline_module[k] for k in ("deadline", "nullspace"))
wedge_mask = sum(1 << (32 + 32*i + j) for i in range(32) for j in range(i+1, 32))

def control(path):
    score, states, ops, _ = replay(path)
    inputs, _, outputs = _parse(path.read_text())
    homes = {addr: u for u, addr in enumerate(inputs)}
    unread = [LINEAR]
    for _, _, src in ops:
        mask = unread[-1]
        for addr in src:
            if addr in homes:
                mask &= ~(1 << homes[addr])
        unread.append(mask)
    assert unread[-1] == 0

    qlive = set(outputs)
    products = []
    basis = {}
    pivot = None
    for k in reversed(range(len(ops))):
        op, dst, src = ops[k]
        operands = [states[k][addr] for addr in src]
        qout = states[k+1][dst] & wedge_mask
        if op == "mul":
            if dst in qlive and qout:
                products.append((k, *(v & LINEAR for v in operands)))
            qlive.discard(dst)
        elif dst in qlive:
            qlive.remove(dst)
            if qout:
                qlive.update(addr for addr, v in zip(src, operands) if v & wedge_mask)
        after = basis.copy()
        for v in operands:
            if not v & wedge_mask:
                add(basis, v & LINEAR)
        if pivot is None and len(basis) == 32:
            pivot = k
            separators = nullspace(after)
    assert pivot is not None and separators
    assert all(not deadline(dual) & unread[pivot+1] for dual in separators)

    observations = []
    for k in (pivot, pivot+1):
        mask = unread[k]
        partner_rows = 4 * sum(
            bool(mask & side) for inner in range(4)
            for side in (0x1111 << inner, 0xf << (16 + 4*inner))
        )
        touch = double = 0
        for index, a, b in products:
            ar, br = a & mask, b & mask
            if index < k:
                assert not ar | br
            touch += bool(ar or br)
            double += bool(ar and br and ar != br)
        assert partner_rows <= touch + double
        observations.append((mask.bit_count(), partner_rows, touch, double))
    print(path.name, score, "pivot", pivot + 1, "exact products", len(products),
          "before/through (unopened, partner rank, touching, double)", observations)

for arg in sys.argv[1:]:
    control(Path(arg))
