"""Tier-cutoff audit of native neighbors and an exhaustive fixed-routing direct frontier."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import random
import sys
import time

from score import score_4x4

swarm = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(next((swarm / 'attempts').glob('attempt_0328*')) / 'work'))
from bridge import Parent, Prices, liveness, signature, canonicalize_ssa, emit_ir_from_ssa, np

def open_text(path):
    if path.exists():
        return path.open()
    return gzip.open(str(path) + '.gz', 'rt')

def records(path):
    with open_text(path) as stream:
        for header in stream:
            if not header.strip():
                continue
            lines = []
            for line in stream:
                if line == 'END\n':
                    break
                lines.append(line)
            else:
                break
            yield header.strip(), ''.join(lines)

def equivalent(life, tags):
    # For fixed-route coloring, only read multiplicities and per-gap
    # co-residence matter. Named copies are numbered within semantic value.
    born, end, reads = life
    counts = Counter()
    labels = []
    for v in range(len(reads)):
        tag = tags[v]
        counts[tag] += 1
        labels.append((tag,counts[tag]))
    perm = sorted(range(len(labels)),key=labels.__getitem__)
    born, end = born[perm], end[perm]
    coexist = (born[:, None] < end) & (born < end[:, None])
    return tuple(labels[i] for i in perm), reads[perm].tobytes(), np.packbits(coexist).tobytes()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('mode', choices=['direct','near','ties'])
    parser.add_argument('path', type=Path)
    parser.add_argument('--seconds', type=float, default=100)
    parser.add_argument('--seed', type=int, default=391)
    parser.add_argument('--limit', type=int, default=0)
    args = parser.parse_args()
    start = time.monotonic()
    counts = Counter()
    seen = set()
    shapes = set()
    root = Parent(Path('work/incumbent.ir').read_text())
    root_prices = Prices(root.prog)
    print('root LP',root_prices.lp,'rational',root_prices.bound(*liveness(root.prog)),flush=True)
    if args.mode == 'direct':
        stream = ((move, pair[0]) if pair else (move, None)
                  for move, pair in root.singles(all_relocations=True))
    else:
        def near_stream():
            if args.mode == 'near':
                recs = list(records(args.path))
                rng = random.Random(args.seed)
                rng.shuffle(recs)
                recs.sort(key=lambda pair:
                          (pair[0].split()[0] == '0', int(pair[0].split()[1])))
            else:
                recs = records(args.path)
            for meta, ir in recs:
                assert score_4x4(ir) == int(meta.split()[1 if args.mode == 'near' else 2])
                yield meta, Parent(ir).prog
        stream = near_stream()
    out = args.path.with_name(args.path.stem + '_' + args.mode)
    cap = 664
    for seq, (move, prog) in enumerate(stream, 1):
        if time.monotonic() - start > args.seconds or (args.limit and seq > args.limit):
            break
        counts['generated'] += 1
        if prog is None:
            counts['illegal'] += 1
            continue
        life = liveness(prog)
        if np.any(life[2][32:] == 0):
            prog = canonicalize_ssa(prog)
            life = liveness(prog)
        sig = signature(prog)
        if sig in seen:
            counts['duplicate'] += 1
            continue
        seen.add(sig)
        if root_prices.bound(*life) > cap:
            counts['root_dual'] += 1
            continue
        from bridge import decompile_semantics
        shape = equivalent(life, decompile_semantics(prog))
        if shape in shapes:
            counts['same_coloring'] += 1
            continue
        shapes.add(shape)
        prices = Prices(prog)
        assign, score, status = prices.solve_cutoff(cap)
        counts[status] += 1
        if assign is not None:
            ir = emit_ir_from_ssa(prog,assign)
            assert score == score_4x4(ir)
            out.with_suffix('.best.ir').write_text(ir)
            out.with_suffix('.exit.json').write_text(json.dumps({'move': move, 'score': score,
                        'sha256': hashlib.sha256(ir.encode()).hexdigest(), 'counts': counts},indent=2))
            print('EXIT',score,move,flush=True)
            break
        if counts['generated'] % 100 == 0:
            print(round(time.monotonic()-start,2),dict(counts),flush=True)
    print('DONE',round(time.monotonic()-start,2),dict(counts),flush=True)

if __name__ == '__main__':
    main()
