"""Coalesce a donor pair and advance a competing producer plus its consumers."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import random
import sys
import time

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
sys.path.insert(0, str(next(ATTEMPTS.glob('attempt_0355*/work'))))
from exchange import allocate, ea, graph, pairs, valid
from dual import Replay, SCALE, lifetimes


def frontier_orders(nodes, readers, marks, rng, count):
    order = tuple(nodes)
    anchors = sorted(order.index(v) for v in readers | set(marks))
    windows = set()
    for center in anchors:
        for width in (7, 11, 15, 19):
            for off in (-2,2,5):
                lo = max(0,center-width//2+off)
                hi = min(len(order),lo+width)
                if any(lo<=order.index(v)<hi for v in marks):
                    windows.add((lo,hi))
    for lo,hi in sorted(windows):
        window = order[lo:hi]
        local = set(window)
        pred = {v:set(nodes[v].srcs)&local for v in window}
        for _ in range(count):
            pending = list(window)
            taken = set()
            perm = []
            weight=rng.choice((.6,.82,.95))
            while pending:
                ready = [v for v in pending if pred[v]<=taken]
                idx = 0
                while idx+1<len(ready) and rng.random()>weight:
                    idx += 1
                v = ready[idx]
                taken.add(v)
                pending.remove(v)
                perm.append(v)
            if tuple(perm)!=window:
                moved = tuple(v for v,w in zip(perm,window) if v!=w)
                yield moved, order[:lo]+tuple(perm)+order[hi:]


def endpoint_orders(nodes, readers, marks, rng, count):
    order=tuple(nodes)
    first,last=sorted(order.index(v) for v in readers)[::len(readers)-1]
    for _ in range(count):
        regions=[]
        trial=list(order)
        for at in (first,last):
            width=rng.choice((6,8,11,14,17))
            lo=max(0,at-rng.randrange(width))
            hi=min(len(order),lo+width)
            if regions and regions[0][1]>lo:
                break
            regions.append((lo,hi))
            pending=list(order[lo:hi])
            members=set(pending)
            chosen=set()
            weight=rng.choice((.57,.77,.93))
            for i in range(lo,hi):
                ready=[v for v in pending if all(s not in members or s in chosen for s in nodes[v].srcs)]
                k=0
                while k+1<len(ready) and rng.random()>weight:
                    k+=1
                v=ready[k]
                trial[i]=v
                chosen.add(v)
                pending.remove(v)
        else:
            if tuple(trial)!=order:
                yield tuple(v for v,w in zip(trial,order) if v!=w),tuple(trial)


def clustered_orders(nodes, readers, marks, mode, rng, samples):
    order = tuple(nodes)
    yield (), order
    if mode == 'fixed':
        return
    if mode == 'endpoints':
        if len(readers)>=2:
            yield from endpoint_orders(nodes, readers, marks, rng, samples)
        return
    if mode == 'frontier':
        yield from frontier_orders(nodes, readers, marks, rng, samples)
        return
    nearest = {order.index(v) for v in readers | set(marks)}
    for i, v in enumerate(order):
        if min(abs(i-j) for j in nearest) > 12:
            continue
        op = nodes[v]
        uses = tuple(w for w in order[i+1:i+9] if v in nodes[w].srcs)
        if op.code not in ('mul', 'add', 'copy') or not uses:
            continue
        if mode == 'bridge' and v in readers:
            continue
        packets = [(v,), (v, uses[0])]
        # Retain the original producer but move both of its frontier readers.
        if len(uses) >= 2:
            packets.extend([uses[:2], (v, *uses[:2])])
        elif uses[0] in nodes:
            next_use = next((w for w in order if uses[0] in nodes[w].srcs), None)
            if next_use is not None and order.index(next_use) <= i+13:
                packets.append((v, uses[0], next_use))
        for packet in packets:
            stripped = tuple(w for w in order if w not in packet)
            for j, anchor in enumerate(stripped):
                if min(abs(order.index(anchor)-k) for k in nearest) > 5:
                    continue
                if abs(order.index(anchor)-i)>19:
                    continue
                trial = stripped[:j]+packet+stripped[j:]
                if trial != order:
                    yield packet, trial


def make_trial(nodes, order, readers, a, source, outs, gap_offset=0, captures=()):
    sequence = [nodes[v] for v in order]
    gap = next(i for i,v in enumerate(order) if v in readers) - gap_offset
    if gap < 0:
        return
    sequence.insert(gap, ea.SSAOp('copy',a,(source,)))
    for new, src, before, consumers in captures:
        gap = next(i for i,op in enumerate(sequence) if op.dest==before)
        sequence = [ea.SSAOp(op.code, op.dest, tuple(new if v==src else v for v in op.srcs))
                    if op.dest in consumers else op for op in sequence]
        sequence.insert(gap, ea.SSAOp('copy',new,(src,)))
    p = valid(sequence,outs)
    if p is not None:
        ids = {op.dest:i for i,op in enumerate(sequence,32)}
        return p, ids


def search(args):
    rng = random.Random(477)
    stats = Counter()
    jobs = []
    replays = {}
    for path in args.seeds:
        p, oldloc = ea.parse_ir_to_ssa(path.read_text())
        _, b, e, *_ = ea.extract_liveness_and_cliques(p)
        roots, users = graph(p)
        if args.dual:
            replays[path] = Replay(p)
        for a,d in pairs(p):
            if oldloc[a]!=1 and oldloc[d]!=1:
                continue
            cheap = a if oldloc[a]==1 else d
            readers = {v for v,_ in users[a]+users[d]}-{a,d}
            if readers.intersection(p.outputs) and (a in p.outputs or d in p.outputs):
                continue
            nodes = {op.dest:ea.SSAOp(op.code,op.dest,tuple(a if s==d else s for s in op.srcs))
                     for op in p.ops if op.dest not in (a,d)}
            marks = tuple(v for v in nodes if b[cheap]<v-31<=e[cheap])
            if not readers or not readers <= nodes.keys() or not marks:
                continue
            span = max(e[a]-b[a],e[d]-b[d])
            if (args.span is not None and span>args.span) or span<args.min_span:
                continue
            sources = [v for v in roots if roots[v]==roots[a] and v not in (a,d)]
            print('seed',str(path),a,d,roots[a],span,marks,flush=True)
            orders = list(clustered_orders(nodes, readers, marks, args.mode, rng, args.samples))
            for order, moved in dict((order,moved) for moved,order in orders).items():
                jobs.append((path,oldloc,nodes,readers,a,d,sources,p.outputs,span,marks,order,moved))
    fixed = [x for x in jobs if not x[-1]]
    more = [x for x in jobs if x[-1]]
    rng.shuffle(more)
    print('orders',len(fixed),len(more),flush=True)
    stop = time.monotonic()+args.seconds
    best, quality = args.cap, (0,0)
    seen = set()
    for path,oldloc,nodes,readers,a,d,sources,outs,span,marks,order,moved in fixed+more:
        if time.monotonic()>stop:
            break
        stats['orders']+=1
        for source in sources:
            for offset in range(args.early+1):
                t = make_trial(nodes,order,readers,a,source,outs,offset)
                if t is None:
                    stats['invalid']+=1
                    continue
                p,ids = t
                b,e,reads = lifetimes(p)
                donor = ids[a]
                shrink = span-(e[donor]-b[donor])
                if shrink<=0:
                    stats['length']+=1
                    continue
                freed = [(w,ids[w]-31) for w in marks]
                if not freed:
                    stats['no released cut']+=1
                    continue
                options = [v for v in ids if v!=a and oldloc[v]>1
                           and any(b[ids[v]]<g<=e[ids[v]] for _,g in freed)]
                if args.mode=='bridge' and moved:
                    options = [v for v in options if v in moved]
                if not options:
                    stats['no competitor']+=1
                    continue
                elig = tuple(sorted(ids[v] for v in options))
                key = tuple(p.ops),p.outputs,elig
                if key in seen:
                    continue
                seen.add(key)
                if args.dual and replays[path].bound(list(ids),b,e,reads,elig)>best*SCALE:
                    stats['integer dual cutoff']+=1
                    continue
                alloc,score,exact = allocate(p,cutoff=best+1,eligible=elig,max_tier=8,time_limit=.45)
                stats[('score',score,exact) if alloc else ('cutoff' if score<10**9 else 'unknown')]+=1
                if not alloc or score==best and (bool(moved),shrink)<=quality:
                    continue
                ir=ea.emit_ir_from_ssa(p,alloc)
                assert ea.verify_and_score_ir(ir)==score
                best,quality=score,(bool(moved),shrink)
                hits=[(v,ids[v],(b[ids[v]],e[ids[v]]),[(w,g) for w,g in freed if b[ids[v]]<g<=e[ids[v]]])
                      for v in options if alloc[ids[v]]==1]
                assert hits
                recipe=dict(seed=str(path), pair=(a,d), merged=(source,donor,alloc[donor],b[donor],e[donor]),
                            shrink=shrink,moved=moved,hits=hits,exact=exact,score=score,order=order,offset=offset)
                (WORK/f'{args.label}.ir').write_text(ir)
                (WORK/f'{args.label}.recipe').write_text(repr(recipe)+'\n')
                print('witness',{k:v for k,v in recipe.items() if k!='order'},flush=True)
                if args.first:
                    return
    print('summary',dict(stats),len(seen),flush=True)


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('seeds',type=Path,nargs='+')
    cli.add_argument('--mode',choices=['fixed','bridge','open','frontier','endpoints'],default='fixed')
    cli.add_argument('--cap',type=int,default=669)
    cli.add_argument('--seconds',type=int,default=50)
    cli.add_argument('--early',type=int,default=2)
    cli.add_argument('--label',default='probe')
    cli.add_argument('--first',action='store_true')
    cli.add_argument('--dual',action='store_true')
    cli.add_argument('--span',type=int)
    cli.add_argument('--min-span',type=int,default=0)
    cli.add_argument('--samples',type=int,default=60)
    search(cli.parse_args())
