"""Seeded test of cancellation-bearing cap-448 histories."""
import argparse
from collections import Counter
import importlib.util
import json
from random import Random

from slot_probe import ANCHORS, HERE, options, solve

generator_spec = importlib.util.spec_from_file_location("template", ANCHORS / "anchored_second.py")
template = importlib.util.module_from_spec(generator_spec)
generator_spec.loader.exec_module(template)

def saturated_173(rng):
    """Give every nominal copy a genuinely new nine-cell direction."""
    high = list(range(10, 33))
    rng.shuffle(high)
    first_partner, partners = high[0], high[1:16]
    direct = list(range(2, 10)) + high[16:]
    rng.shuffle(direct)
    ops = [('add', 1, 1, first_partner)]
    untouched = {2, 3, 4}
    for a, b in zip(direct, partners, strict=True):
        ops.append(('copy', 1, b))
        if a in untouched:
            dst = a
            untouched.remove(a)
        else:
            dst = rng.choice([i for i in (1, 2, 3, 4) if i not in untouched])
        ops.append(('add', dst, a, 1))
    for n in range(2):
        # At late cuts most directions are eligible to enter the mask.
        choices = [i for i in range(23, len(ops)+1) if ops[i-1][0] != 'copy']
        i = rng.choice(choices)
        safe = [a for a in range(1, 5) if any(op == 'add' and a in src
                                              for op, _, *src in ops[:i])]
        ops.insert(i, ('cancel', rng.choice(safe), n))
    return [], ops

def samples(row, trials, pairs, seconds, soft, saturated):
    rng = Random(350 + row)
    template.RNG = rng
    text = next(line for line in (ANCHORS / "frontier448.txt").read_text().splitlines()
                if line.startswith(f"{row} "))
    meta, body = text.split("|")
    distinct = int(meta.split()[1])
    vals = list(map(int, body.split()))
    c, n0, n1, n4, m4, _, _, _, _, _, r9, _, _, d = vals
    count = Counter()
    for trial in range(trials):
        if saturated:
            assert row == 173
            clean, ops = saturated_173(rng)
        else:
            clean, ops = template.draft(c, n0, n1, n4, d, True)
        if template.prepare(clean, ops, n0, n1, n4, m4, r9 - 31) is None:
            count['invalid draft'] += 1
            continue
        # The linear parts of cancellation instructions are deliberately free.
        # Random masks over the already touched inputs are one sampled subset.
        mem = {a: 1 << (a - 1) for a in range(1, 33)}
        touched = 0
        masks = [0] * d
        for op, dst, *src in ops:
            if op == 'cancel':
                masks[src[0]] = (rng.getrandbits(32) | rng.getrandbits(32)) & touched
                mem[dst] = masks[src[0]]
            elif op == 'add':
                touched |= mem[src[0]] | mem[src[1]]
                mem[dst] = mem[src[0]] ^ mem[src[1]]
            else:
                mem[dst] = mem[src[0]]
        data = dict(row=vals, distinct=distinct, clean=clean, ops=ops)
        opts = options(ops, masks)
        forms = {v for v, _, _ in opts}
        if any(sum((v >> i) & 1 for v in forms) < 2 for i in range(32)):
            count['single-coordinate prefilter'] += 1
            continue
        if 2 * vals[7] + 3 * sum(max(0, v.bit_count() - 1) for v in forms) < 128:
            count['incidence prefilter'] += 1
            continue
        if soft:
            unrestricted = solve(data, masks, pair_cuts=pairs, budget='any',
                                 seconds=seconds, soft=True)
            zero = solve(data, masks, pair_cuts=pairs, budget='zero',
                         seconds=seconds, soft=True)
            count[(unrestricted[0], zero[0])] += 1
            if unrestricted[0] == zero[0] == 'OPTIMAL':
                delta = zero[1] - unrestricted[1]
                count[f'shortage gap {delta}'] += 1
                if delta > 0:
                    path = HERE / f'row-{row}-shortage-{unrestricted[1]}-{zero[1]}.json'
                    if not path.exists():
                        path.write_text(json.dumps(dict(**data, masks=masks, unrestricted=unrestricted,
                                                        zero=zero, trial=trial))+'\n')
            continue
        unrestricted = solve(data, masks, pair_cuts=pairs, budget='any', seconds=seconds)
        count[unrestricted[0]] += 1
        if unrestricted[3] is not None:
            optimum = solve(data, masks, pair_cuts=pairs, seconds=seconds)
            count[f'optimized {optimum[0]} {optimum[1]}'] += 1
            if optimum[3] is not None:
                tag = 'pair' if pairs else 'single'
                path = HERE / f'row-{row}-{tag}-{optimum[0]}-{optimum[1]}.json'
                if not path.exists():
                    path.write_text(json.dumps(dict(**data, masks=masks, solution=optimum, trial=trial))+'\n')
            if optimum[0] == 'OPTIMAL' and optimum[1] > 0:
                print('positive witness', row, trial, optimum[:3], flush=True)
    print(row, dict(count), flush=True)

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('rows', nargs='+', type=int)
    parser.add_argument('--trials', type=int, default=100)
    parser.add_argument('--seconds', type=float, default=.1)
    parser.add_argument('--pairs', action='store_true')
    parser.add_argument('--soft', action='store_true')
    parser.add_argument('--saturated', action='store_true')
    args = parser.parse_args()
    for row in args.rows:
        samples(row, args.trials, args.pairs, args.seconds, args.soft, args.saturated)
