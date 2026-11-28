"""Retime both relay paths and enumerate ordered three-copy packets."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import random
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(next(HERE.parents[1].glob("attempt_0106*/work"))))
from relay import ea, input_routes

def routed(program, moves, partitions):
    _, copies, uses = input_routes(program)
    replacements = {}
    for root, partition in partitions.items():
        homes = [root] + [program.ops[i].dest for i in copies[root]]
        replacements.update(zip(uses[root], (homes[k] for k in partition)))
    landing = {}
    moving = set()
    for gap, packet in moves:
        landing[gap] = packet
        moving.update(packet)
    order = []
    for i in range(len(program.ops)):
        order.extend(landing.get(i, ()))
        if i not in moving:
            order.append(i)
    defined = set(range(32))
    ops = []
    for i in order:
        op = program.ops[i]
        sources = tuple(replacements.get((i,j), s) for j,s in enumerate(op.srcs))
        if not set(sources) <= defined:
            return
        ops.append(ea.SSAOp(op.code, op.dest, sources))
        defined.add(op.dest)
    return ea.canonicalize_ssa(ea.SSAProgram(ops, program.outputs))

def menu():
    # First try a genuine alteration of the prior witness.
    for gap in (96, 97, 98, 99, 100, 101):
        for packet in ((97,), (100,), (97,100), (94,97), (97,94)):
            yield ((gap,packet),), {}
    for positions in ((85,86,97), (86,94,97), (94,97,100), (90,94,97), (85,86,94)):
        for packet in permutations(positions):
            for gap in range(min(positions)-2,99):
                yield ((gap,packet),), {}
    rng = random.Random(529)
    parts = [p for p in product(range(3),repeat=4) if 1 in p and p.count(2)>=2]
    joint = list(product(range(94,99), range(98,103), range(111,115), range(114,118)))
    rng.shuffle(joint)
    for a,b,c,d in joint:
        part30 = rng.choice(parts)
        part29 = rng.choice(parts)
        yield ((a,(97,)),(b,(100,)),(c,(113,)),(d,(116,))), {29:part29,30:part30}

def main():
    base,_ = ea.parse_ir_to_ssa((HERE/'relay_seed.ir').read_text())
    seen={tuple(base.ops)}
    counts=Counter()
    best=670
    for moves,parts in menu():
        trace=routed(base,moves,parts)
        if trace is None or len(trace.ops)!=len(base.ops) or tuple(trace.ops) in seen:
            counts['invalid_or_duplicate']+=1
            continue
        seen.add(tuple(trace.ops))
        addresses,score,exact=ea.solve_tier_exact(trace,max_tier=8,cutoff=best+1,time_limit=1)
        counts[str(score) if addresses and exact else 'excluded' if exact or score<10**9 else 'unresolved']+=1
        if addresses and exact and score<best:
            best=score
            ir=ea.emit_ir_from_ssa(trace,addresses)
            assert ea.verify_and_score_ir(ir)==score
            (HERE/'pilot.ir').write_text(ir)
            (HERE/'pilot.recipe').write_text(repr((moves,parts,score))+'\n')
            print('witness',score,moves,parts,flush=True)
    print(dict(counts),flush=True)

if __name__ == '__main__':
    main()
