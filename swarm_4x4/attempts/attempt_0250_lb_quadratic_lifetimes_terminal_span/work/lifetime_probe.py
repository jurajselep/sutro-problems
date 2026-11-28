"""Follow a single output coefficient through its physical read occurrences."""
import sys
from pathlib import Path

sys.dont_write_bytecode = True
WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parent.parent
sys.path.insert(0, str(next(ATTEMPTS.glob('attempt_0159_*/work'))))
from trace_ports import build, rank_mod


def probe(path, old, partner, expected_branch, *, only_witness=True):
    cost, states, args, kinds, dst, quad, outs, linear = build(path, with_linear=True)
    homes = list(map(int, path.read_text().splitlines()[0].split(',')))
    i, j = sorted((homes.index(1), homes.index(partner)))
    mask = 1 << (32 * i + j)
    cut = max(t for t in range(len(args)) if rank_mod([], [
        linear[v] for s, reads in args.items() if s > t
        for v, _ in reads if not quad[v]]) == 32)
    assert old <= cut and bool(quad[old] & mask)
    assert old not in states[cut].values()
    out, = [v for v in outs if quad[v] & mask]
    end = len(args) + 1
    events = [(t, slot, a, v) for t, reads in args.items()
              for slot, (v, a) in enumerate(reads)]
    events.extend((end, slot, dst[v], v) for slot, v in enumerate(outs))

    # Each odd terminal path is recorded by its originating version. XOR removes
    # both copies when a source contribution cancels in the selected output.
    cut_versions = set(states[cut].values())
    tags = {v: ({v} if quad[v] & mask else set()) for v in cut_versions}
    for t, reads in args.items():
        if t <= cut:
            continue
        if kinds[t] == 'mul':
            tags[t] = {t} if quad[t] & mask else set()
        else:
            tags[t] = set()
            for v, _ in reads:
                tags[t] ^= tags[v]
        assert bool(len(tags[t]) % 2) == bool(quad[t] & mask)
    retained = sorted(tags[out] & cut_versions)
    fresh = sorted(tags[out] - cut_versions)
    assert (len(retained) + len(fresh)) % 2 == 1
    branch = 'retention' if len(retained) % 2 else 'recomputation'
    assert branch == expected_branch
    # Independently propagate terminal demand backwards. A multiply ends
    # quadratic demand, since its result is a fresh injection.
    pending = {out}
    demanded = set()
    for t in range(len(args), cut, -1):
        if t in pending and kinds[t] != 'mul':
            demanded.add(t)
            pending.remove(t)
            for v, _ in args[t]:
                pending.symmetric_difference_update([v])
    assert {v for v in pending if quad[v] & mask} == set(retained + fresh)
    seed = (retained if branch == 'retention' else fresh)[0]
    def terminal_read(origin):
        return next(e for e in events if e[0] > cut and e[3] == origin
                    and (e[0] in demanded or (e[0] == end and e[3] == out))
                    and origin in tags[out if e[0] == end else e[0]])

    event = terminal_read(seed)
    charges = [event]
    if branch == 'recomputation':
        charges += [e for e in events if e[0] == seed]

    live = {v for t, _, a, v in events if t > cut and states[cut].get(a) == v}
    width = rank_mod([quad[t] << 32 for t in kinds if t > cut and kinds[t] == 'mul'],
                     [quad[v] << 32 | linear[v] for v in live])
    assert width >= 35
    reserved = {next(e for e in events if e[0] > cut and e[3] == v) for v in live}
    if not only_witness:
        assert branch == 'retention'
        charges += [e for e in events if e != event and e[0] > cut and e[3] == seed]
    extra = {s: sum(e[2] > s and e not in reserved for e in charges) for s in (16, 25)}
    q4 = sum(e[0] < end and e[2] > 4 and bool(quad[e[3]]) for e in charges)
    floors = {s: 35 - s + n for s, n in extra.items()}
    for s, n in extra.items():
        assert sum(e[2] > s for e in events) >= width - s + n
    print(f"{path.stem}: {branch} cost={cost} cut={cut} width={width} "
          f"retained={retained} fresh={fresh} use={event} charged={charges} "
          f"extra={extra} charged Q4={q4}")
    terminal_occurrences = {terminal_read(v) for v in retained + fresh}
    assert len(terminal_occurrences) == len(retained) + len(fresh)
    terminal_q4 = sum(t < end and a > 4 for t, _, a, _ in terminal_occurrences)
    print(f"  joint terminal charges {sorted(terminal_occurrences)} Q4>={terminal_q4}")
    return floors[16], floors[25], max(q4, terminal_q4)


def main():
    source = next(ATTEMPTS.glob('attempt_0225_*/work/frontier_summary.log'))
    rows = [tuple(map(int, line.split())) for line in source.read_text().splitlines()[4:]]
    assert len(rows) == 21 and all(r[11:13] == (20, 10) for r in rows)
    lines = (WORK.parent / 'candidate/best_4x4.ir').read_text().splitlines()
    def add_output_cycle(ops, partner, positive, negative):
        provisional = WORK / 'before_cycle.ir'
        provisional.write_text('\n'.join([lines[0], *ops]) + '\n')
        _, _, _, _, dst, quad, outs, _ = build(provisional, with_linear=True)
        homes = list(map(int, lines[0].split(',')))
        i, j = sorted((homes.index(1), homes.index(partner)))
        d, = [dst[v] for v in outs if quad[v] & (1 << (32 * i + j))]
        return [*ops[:-1], f'add {d},{d},{positive}', f'sub {d},{d},{negative}', ops[-1]]

    retain = ['mul 16,1,3', 'copy 40,16', 'copy 16,3', *lines[2:]]
    recompute = ['mul 60,1,4', 'copy 60,3', *lines[1:]]
    high_recompute = recompute.copy()
    producer = high_recompute.index('mul 16,1,4')
    high_recompute[producer] = 'mul 63,1,4'
    for t in range(producer + 1, len(high_recompute) - 1):
        op, fields = high_recompute[t].split()
        dest, *src = map(int, fields.split(','))
        high_recompute[t] = f"{op} " + ','.join(map(str, [dest, *[63 if a == 16 else a for a in src]]))
        if dest == 16:
            break

    cancel = ['mul 60,1,4', 'copy 61,60', 'mul 62,1,4', 'copy 60,3', *lines[1:]]
    cancel = add_output_cycle(cancel, 4, 61, 62)
    double_use = retain.copy()
    first_suffix_copy = double_use.index('copy 1,5')
    double_use.insert(first_suffix_copy, 'copy 61,40')
    double_use = add_output_cycle(double_use, 3, 61, 61)
    cases = [
        ('retain_cut_read', retain, 1, 3, 'retention', True),
        ('fresh_cheap', recompute, 1, 4, 'recomputation', True),
        ('retain_read_twice', double_use, 1, 3, 'retention', False),
        ('recomputed_high_result', high_recompute, 1, 4, 'recomputation', True),
        ('cancel_live_carries', cancel, 1, 4, 'recomputation', True),
    ]
    for name, ops, old, partner, branch, only_witness in cases:
        path = WORK / f'{name}.ir'
        path.write_text('\n'.join([lines[0], *ops]) + '\n')
        r16, r25, q4 = probe(path, old, partner, branch, only_witness=only_witness)
        survivors = sum(r[11] >= r16 and r[12] >= r25 and r[5] >= q4 for r in rows)
        print(f'  cap-448 survivors {survivors}/{len(rows)} (R16>={r16}, R25>={r25}, Q4>={q4})')


if __name__ == '__main__':
    main()
