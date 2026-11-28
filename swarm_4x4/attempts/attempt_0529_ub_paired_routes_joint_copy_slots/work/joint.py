"""Screen coupled whole-input route changes and allocate surviving full traces."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import random
import time

import numpy as np

from pilot import HERE, ea, input_routes
from price import SCALE, Screen


def compiled(program, replacements):
    _, copies, uses = input_routes(program)
    removed = set()
    inserts = defaultdict(list)
    reads = {}
    fresh = 32 + len(program.ops)
    for root, (gaps, part) in replacements.items():
        removed.update(copies[root])
        nodes = [root]
        for gap in gaps:
            inserts[gap].append(ea.SSAOp('copy', fresh, (nodes[-1],)))
            nodes.append(fresh)
            fresh += 1
        reads.update(zip(uses[root], (nodes[k] for k in part)))
    tied = [g for g in inserts if len(inserts[g]) > 1]
    for tie_order in product(*(permutations(inserts[g]) for g in tied)):
        grouped = dict(inserts)
        grouped.update(zip(tied, tie_order))
        ops = []
        for i, op in enumerate(program.ops):
            ops.extend(grouped.get(i, ()))
            if i not in removed:
                srcs = tuple(reads.get((i,j), v) for j,v in enumerate(op.srcs))
                ops.append(ea.SSAOp(op.code,op.dest,srcs))
        available = set(range(32))
        for op in ops:
            if any(v not in available for v in op.srcs):
                break
            available.add(op.dest)
        else:
            yield ea.canonicalize_ssa(ea.SSAProgram(ops, program.outputs))


def alternatives(screen, root, width, all_served, both_final):
    """Return independent integer dual increments for each projected route."""
    read = np.array([i for i,_ in screen.uses[root]])
    edits, fees = [], []
    for hops in (0,1,2):
        for part in product(range(hops+1),repeat=4):
            if set(range(1,hops+1)) - set(part):
                continue
            if hops==2:
                if all_served and 0 not in part:
                    continue
                if both_final and part.count(2)<2:
                    continue
                if part[-1]!=2:
                    continue
            gap_lists=[]
            for stage in range(1,hops+1):
                last=int(read[np.array(part)>=stage].min())
                gaps = set(range(max(0,last-width), last+1))
                gaps.update(i for i in screen.copies[root] if i<=last)
                if stage==1:
                    # Include the reads' trailing cuts so the original can serve
                    # the first product before a long-lived relay is written.
                    gaps.update(int(i+1) for i in read if i<last)
                gap_lists.append(sorted(gaps))
            placements = [g for g in product(*gap_lists) if tuple(sorted(g))==g]
            if not placements:
                continue
            cuts=np.asarray(placements,dtype=np.int64).reshape(len(placements),hops)
            deltas = []
            for pref, old in zip(screen.prefixes, screen.fixed):
                cost = np.full(len(placements), -old[root], dtype=np.int64)
                for stage in range(hops+1):
                    mask=np.array(part)==stage
                    read_end = int(read[mask].max()+1) if mask.any() else 0
                    begin = cuts[:,stage-1] if stage else np.zeros(len(placements),dtype=np.int64)
                    end = np.maximum(read_end,cuts[:,stage]) if stage<hops else np.full(len(placements),read_end)
                    reads = part.count(stage)+(stage<hops)
                    cost += (pref[end]-pref[begin]+reads*SCALE*screen.tier).min(axis=1)
                deltas.append(cost)
            edits.extend((g,part) for g in placements)
            fees.append(np.array(deltas).T)
    return edits,np.vstack(fees)


def analyze(trace, addresses, roots):
    _, copies, uses = input_routes(trace)
    result = {}
    for root in roots:
        homes = [root]+[trace.ops[i].dest for i in copies[root]]
        part = [homes.index(trace.ops[i].srcs[j]) for i,j in uses[root]]
        result[root] = (copies[root], part, [addresses[v] for v in homes])
    return result


def run(args):
    rng=random.Random(529)
    start=time.monotonic()
    total=Counter()
    seen=set()
    best=args.cap
    quality=()
    for path in args.sources:
        base,_=ea.parse_ir_to_ssa(path.read_text())
        screen=Screen(base,8)
        print('source',str(path),[x/SCALE for x in screen.offsets],flush=True)
        plans={r:alternatives(screen,r,args.width,args.all_served,args.both_final) for r in range(32)}
        limits={r:f.min(axis=0) for r,(_,f) in plans.items()}
        pairs=list(combinations(range(32),2))
        rng.shuffle(pairs)
        pairs.sort(key=lambda p: -sum(r in args.roots for r in p))
        source_counts=Counter()
        for left,right in pairs:
            if not any(r in args.roots for r in (left,right)):
                continue
            if time.monotonic()-start>args.seconds:
                break
            le,lf=plans[left]
            re,rf=plans[right]
            source_counts['pairs']+=1
            source_counts['route_pairs']+=len(le)*len(re)
            max_fee=best*SCALE-np.array(screen.offsets)
            li=np.flatnonzero(np.all(lf+limits[right]<=max_fee,axis=1))
            ri=np.flatnonzero(np.all(rf+limits[left]<=max_fee,axis=1))
            if not len(li) or not len(ri):
                continue
            trace_count=0
            if args.per_pair:
                rng.shuffle(li)
                rng.shuffle(ri)
            for i in li:
                one=le[i]
                compatible=np.flatnonzero(np.all(lf[i]+rf[ri]<=max_fee,axis=1))
                for m in compatible:
                    j=ri[m]
                    two=re[j]
                    if not (len(one[0])==2 and left in args.roots or len(two[0])==2 and right in args.roots):
                        continue
                    source_counts['eligible_projection']+=1
                    if time.monotonic()-start>args.seconds:
                        break
                    floor=max(lf[i]+rf[j]+screen.offsets)
                    if floor>best*SCALE:
                        continue
                    for trace in compiled(base,{left:one,right:two}):
                        key=tuple(trace.ops),trace.outputs
                        if key in seen:
                            continue
                        seen.add(key)
                        trace_count+=1
                        addresses,score,exact=ea.solve_tier_exact(trace,max_tier=8,cutoff=best+1,time_limit=1)
                        assert score*SCALE>=floor
                        source_counts[str(score) if addresses and exact else
                                      'cutoff' if not addresses and score<10**9 else 'unresolved']+=1
                        if not addresses or not exact:
                            continue
                        routes=analyze(trace,addresses,(left,right))
                        chains=[v for _,p,v in routes.values() if len(v)==3]
                        rank=(sum(len(set(p))==3 for _,p,v in routes.values() if len(v)==3),
                              sum(len(set(map(ea.addr_cost,v))) for v in chains),
                              sum(any(b==a+1 for a,b in zip(c,c[1:])) for c,_,_ in routes.values()))
                        if score<best or score==best and rank>quality:
                            best,quality=score,rank
                            ir=ea.emit_ir_from_ssa(trace,addresses)
                            assert ea.verify_and_score_ir(ir)==score
                            (HERE/f'{args.label}.ir').write_text(ir)
                            recipe=(str(path),{left:one,right:two},score, routes)
                            (HERE/f'{args.label}.recipe').write_text(repr(recipe)+'\n')
                            print('witness',recipe,'floor',floor/SCALE,flush=True)
                        if best<args.cap and best<665:
                            return
                    if args.per_pair and trace_count>=args.per_pair:
                        break
                if time.monotonic()-start>args.seconds or args.per_pair and trace_count>=args.per_pair:
                    if args.per_pair and trace_count>=args.per_pair:
                        source_counts['quota_pairs']+=1
                    break
        total.update(source_counts)
        print('source summary',dict(source_counts),round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>args.seconds:
            break
    print('summary',dict(total),'distinct',len(seen),round(time.monotonic()-start,1),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('label')
    parser.add_argument('sources',type=Path,nargs='+')
    parser.add_argument('--cap',type=int,default=664)
    parser.add_argument('--seconds',type=float,default=160)
    parser.add_argument('--per-pair',type=int,default=0)
    parser.add_argument('--width',type=int,default=6)
    parser.add_argument('--roots',type=int,nargs='+',default=list(range(32)))
    parser.add_argument('--all-served',action='store_true')
    parser.add_argument('--both-final',action='store_true')
    run(parser.parse_args())
