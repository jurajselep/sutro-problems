"""Dependency-safe instruction slides coupled to a useful two-hop input route."""
import argparse
from collections import Counter
from pathlib import Path
import random
from probe import ea, input_routes, rebuild

HERE = Path(__file__).resolve().parent

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--limit', type=int, default=1200)
    parser.add_argument('--seed', type=int, default=213)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    top = (666,0,0,0)
    seen = set()
    counts = Counter()
    probes = [
        ((30,((97,106),(1,1,2,2))), None),
        ((29,((113,113),(1,2,2,2))), None),
        ((29,((113,113),(1,2,2,2))), (30,((97,),(1,1,1,1)))),
        ((31,((82,82),(1,2,2,2))), (7,((87,),(1,1,1,1)))),
        ((30,((98,106),(1,1,2,2))), None),
        ((29,((113,121),(1,1,2,2))), None),
        ((31,((82,87),(1,2,2,2))), None),
        ((29,((110,121),(0,1,2,2))), None),
        ((30,((98,106),(0,1,2,2))), None),
        ((31,((83,91),(0,1,2,2))), None),
    ]
    control,_ = ea.parse_ir_to_ssa((HERE/'control.ir').read_text())
    sem = ea.decompile_semantics(control)
    _,cc,uses = input_routes(control)
    proposals = []
    for j, (one, two) in enumerate(probes):
        r, proposal = one
        edits = dict([one] + ([two] if two else []))
        important = {pos for rr in edits for pos,_ in uses[rr]}
        important.update(g for slots,_ in edits.values() for g in slots)
        assert all(control.ops[i].code != 'copy' for i,_ in uses[r])
        built = rebuild(control,edits)
        proposals.append((j,built,None))
        # Map the semantic order consistently even for inserted same-input copies.
        removed = {pos for rr in edits for pos in cc[rr]}
        added = Counter(g for slots,_ in edits.values() for g in slots)
        index = {}
        cursor = 0
        for i in range(len(control.ops)):
            cursor += added[i]
            if i not in removed:
                index[i] = cursor
                cursor += 1
        assert cursor == len(built.ops)
        ops = built.ops
        consumer = {i: [] for i in range(len(ops))}
        for i, op in enumerate(ops):
            for src in op.srcs:
                if src>=32:
                    consumer[src-32].append(i)
        for old_i,i in index.items():
            if min(abs(old_i-k) for k in important)>3:
                continue
            op = ops[i]
            if op.code=='copy':
                continue
            lower = max((v-32 for v in op.srcs),default=-1)+1
            upper = min(consumer[i],default=len(ops))
            for k in range(max(lower,i-6),min(upper,i+7)+1):
                if i<=k<=i+1:
                    continue
                ordered = list(ops)
                ordered.pop(i)
                ordered.insert(k-(k>i),op)
                pr = ea.canonicalize_ssa(ea.SSAProgram(ordered,built.outputs))
                proposals.append((j,pr,(old_i,i,k,sem[control.ops[old_i].dest])))
    bare = proposals
    rng.shuffle(bare)
    # Process unshifted references, then a seeded mix of legal shifts.
    bare.sort(key=lambda p: p[2] is not None)
    print('menu',len(bare),flush=True)
    for j, pr, slide in bare:
        key = tuple(pr.ops)
        if key in seen:
            continue
        if len(seen)>=args.limit:
            break
        seen.add(key)
        addr,cost,exact=ea.solve_tier_exact(pr,cutoff=top[0]+1,max_tier=8,time_limit=1)
        if not addr:
            counts['cutoff' if cost<10**9 else 'unresolved'] += 1
            continue
        counts[cost,exact]+=1
        (root,(gaps,part)), _ = probes[j]
        _,copies,_ = input_routes(pr)
        addresses = [addr[root]]+[addr[pr.ops[i].dest] for i in copies[root]]
        tiers = set(map(ea.addr_cost,addresses))
        rank = (cost,-len(tiers),-len(set(part)),-(copies[root][1]-copies[root][0]))
        if rank<top:
            top=rank
            ir=ea.emit_ir_from_ssa(pr,addr)
            assert ea.verify_and_score_ir(ir)==cost
            (HERE/'slide.ir').write_text(ir)
            print('witness',j,probes[j],slide,cost,exact,addresses,copies[root],flush=True)
    print('summary',len(seen),dict(counts),flush=True)

if __name__=='__main__':
    main()
