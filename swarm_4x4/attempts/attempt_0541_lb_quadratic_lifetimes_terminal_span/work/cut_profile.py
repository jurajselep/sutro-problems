"""Cut quotient profile with exact, recombined and cut-origin linear credits."""
import json
import sys
from pathlib import Path
from ir_replay import LINEAR, add, product, replay


def gap(base, targets):
    joined = base.copy()
    for target in targets:
        add(joined, target)
    return len(joined) - len(base)


def profile(path):
    score, states, ops, deadlines = replay(path)
    target = [q for _, q in deadlines.values()]
    live = {addr for addr, _ in deadlines.values()}
    pure_reads, operands, recombined, exact = {}, {}, {}, {}
    records = []
    for cut in range(len(ops), -1, -1):
        low = [states[cut][a] for a in live if a <= 25]
        free = recombined.copy()
        for value in low:
            add(free, value >> 32)
        full = len(pure_reads)
        qr = gap(recombined, target)
        qe = gap(exact, target)
        low_linear = {}
        for value in low:
            add(low_linear, value & LINEAR)
        joint_quad = gap(free, target)
        # Compute the rank of the required pure read span modulo cheap directions.
        linear_deficit = gap(low_linear, pure_reads.values())
        high = sum(a > 25 for a in live)
        assert linear_deficit + joint_quad <= high, (path, cut)
        assert full + qe <= len(live), (path, cut)
        records.append(dict(cut=cut, pure=full, operand=len(operands),
                            recombined=qr, exact=qe, width=full + qr,
                            exact_width=full + qe, high=high,
                            tier_floor=linear_deficit + joint_quad))
        if cut:
            op, dst, src = ops[cut-1]
            live.discard(dst)
            live.update(src)
            for addr in src:
                value = states[cut-1][addr]
                if value <= LINEAR:
                    add(pure_reads, value)
            if op == "mul":
                add(exact, states[cut][dst] >> 32)
                for addr in src:
                    value = states[cut-1][addr] & LINEAR
                    old = list(operands.values())
                    add(operands, value)
                    if len(operands) > len(old):
                        for other in old + [value]:
                            add(recombined, product(value, other) >> 32)
    records.reverse()
    critical = next((row for row in reversed(records) if row["pure"] == 32), None)
    maxima = {key: max(records, key=lambda row: row[key])
              for key in ("width", "exact_width", "tier_floor")}
    return dict(path=str(path), score=score, critical=critical, maxima=maxima,
                records=records)


if __name__ == "__main__":
    for name in sys.argv[1:]:
        print(json.dumps(profile(Path(name))))
