"""Replay a finalization cut with rank-class masks and independent birth epochs."""
import argparse
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path
import sys

ATTEMPTS = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0325_*/work"))))
from tagged_ports import OUTPUT_MASKS, build, form_rank, optimize, prepare, rank_compatible, signature


def options(trace, cut, stop, prepared, mode, block_ranks):
    _, states, args, kinds, _, quad, ends = trace
    groups, carried, mask, _, _ = prepared
    ordinary = {v: signature(q, OUTPUT_MASKS) for v, q in quad.items()}
    anchors = sorted(t for t in ends if cut < t <= stop)
    epoch = 1
    tagged = {v: (q,) + (0,) * len(anchors) for v, q in carried.items() if v <= cut}
    for step in range(cut + 1, stop + 1):
        if kinds[step] == "mul":
            tagged[step] = tuple(quad[step] if i == epoch else 0
                                 for i in range(len(anchors) + 1))
        else:
            value = [0] * (len(anchors) + 1)
            for v, _ in args[step]:
                for i, component in enumerate(tagged[v]):
                    value[i] ^= component
            tagged[step] = tuple(value)
        if step == anchors[epoch - 1]:
            epoch += 1
    rank = cache(form_rank)
    if block_ranks is None:
        blocks = OUTPUT_MASKS
    else:
        targets = {t for r in block_ranks for t, _ in groups.get(r, [])}
        blocks = tuple(block for t, block in zip(ends, OUTPUT_MASKS) if t in targets)

    split = {v: (rank(c), rank(quad[v] ^ c)) for v, c in carried.items()}
    split_bits = {v: (c & mask, (quad[v] ^ c) & mask) for v, c in carried.items()}

    def epoch_rank(form):
        return signature(form, blocks) if mode == "blocks" else (rank(form),)

    epochs = {v: tuple(r for q in tag[1:] for r in epoch_rank(q))
              for v, tag in tagged.items()}
    epoch_bits = {v: tuple(q & mask for q in tag[1:]) for v, tag in tagged.items()}
    for step in range(cut + 1, stop + 1):
        if kinds[step] == "mul":
            continue
        if not quad[step] and not any(tagged[step]):
            continue
        resident = [(v, a) for a, v in states[step - 1].items()]
        pairs = (((v, a),) for v, a in resident) if kinds[step] == "copy" else (
            combinations_with_replacement(resident, 2))
        old, new = set(), set()
        for ports in pairs:
            v = ports[0][0]
            w = ports[-1][0]
            if len(ports) == 1:
                compatible = all(data[v] == data[step]
                                 for data in (ordinary, split, split_bits))
                rank_ok = epochs[v] == epochs[step]
                bits_ok = epoch_bits[v] == epoch_bits[step]
                exact_ok = tagged[v] == tagged[step]
            else:
                compatible = all(rank_compatible(data[v], data[w], data[step])
                                 for data in (ordinary, split)) and all(
                    x ^ y == z for x, y, z in zip(split_bits[v], split_bits[w], split_bits[step]))
                rank_ok = rank_compatible(epochs[v], epochs[w], epochs[step])
                bits_ok = all(x ^ y == z for x, y, z in
                              zip(epoch_bits[v], epoch_bits[w], epoch_bits[step]))
                exact_ok = mode != "exact" or all(
                    x ^ y == z for x, y, z in zip(tagged[v], tagged[w], tagged[step]))
            refined = ((mode == "bits" or rank_ok) and (mode == "rank" or bits_ok)
                       and (mode != "exact" or exact_ok))
            if compatible:
                charged = tuple(sorted((v, a) for v, a in ports if quad[v]))
                old.add(charged)
                if refined:
                    new.add(charged)
        actual = tuple(sorted((v, a) for v, a in args[step] if quad[v]))
        assert actual in new, (step, actual)
        yield step, old, new


def probe(path, cuts, tiers, mode, ranks, block_ranks):
    trace = build(path)
    cost, _, args, _, _, quad, ends = trace
    finals = sorted(ends)
    for cut_index in cuts:
        cut = finals[cut_index - 1]
        stop = finals[-1]
        prepared = prepare(trace, cut, stop, ranks)
        groups, _, _, deadlines, merges = prepared
        gates = list(options(trace, cut, stop, prepared, mode, block_ranks))
        for tier in tiers:
            old = optimize(gates, tier, deadlines, merges, tagged=False)
            new = optimize(gates, tier, deadlines, merges, tagged=True)
            cheap, expensive = (sum(bool(quad[v]) and ((a > tier) == high)
                                    for s in range(cut + 1, stop + 1) for v, a in args[s])
                                for high in (False, True))
            assert all(a <= b <= c for a, b, c in
                       zip(old, new, (cheap, expensive, cheap + expensive, cheap + 2*expensive)))
            print(path.name, cost, cut_index, tier, {r: len(g) for r,g in sorted(groups.items())},
                  old, new, [cheap, expensive], flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("paths", type=Path, nargs="+")
    cli.add_argument("--cuts", type=int, nargs="+", default=[3, 7])
    cli.add_argument("--tiers", type=int, nargs="+", default=[4, 16, 25])
    cli.add_argument("--mode", choices=["both", "rank", "bits", "blocks", "exact"], default="both")
    cli.add_argument("--ranks", type=int, nargs="+")
    cli.add_argument("--block-ranks", type=int, nargs="+")
    cfg = cli.parse_args()
    for path in cfg.paths:
        probe(path, cfg.cuts, cfg.tiers, cfg.mode, cfg.ranks, cfg.block_ranks)
