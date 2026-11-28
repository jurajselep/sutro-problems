"""Scan frozen-trace neighborhoods with exact cut transitions and bounded width."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import random
import subprocess
import time

from tier_forest import encode, replay
from forest import Panel, WORK, ea


def run(args):
    rng = random.Random(184)
    deadline = time.monotonic() + args.seconds
    raw = args.anchor.read_text()
    pairs = [(6,10), (3,7), (5,9), (6,7), (1,9), (2,6), (10,14), (11,15),
             (0,4), (4,8), (8,12), (12,13), (0,8), (0,12),
             (5,6,10), (6,9,10), (2,6,10), (6,10,14), (3,7,11),
             (5,6,9,10), (2,6,10,14), (3,7,11,15), (0,4,8,12)]
    if args.mode in ('wide', 'balanced'):
        pairs += [p for p in combinations(range(16),2) if p not in pairs]
    panels = {out:Panel(raw,out) for out in pairs}
    control = next(iter(panels.values()))
    _, b, e, r, _, _ = ea.extract_liveness_and_cliques(control.program)
    tiers = {v:ea.addr_cost(a) for v,a in control.address.items()}
    available = Counter()
    totals = Counter()
    jobs = []
    hot = {112, 117, 118, 122, 126, 128, 141, 159}
    hot.update(v for v,s in control.semantic.items()
               if s[0] in ('A','B') and tiers[v] == 2 and r[v] >= 3)
    neighbors = {}
    for pair,panel in panels.items():
        eligible = {v for v in range(len(b)) if r[v] and v not in panel.ids.values()
                    and not (control.semantic[v][0]=='C' and control.semantic[v][1] in pair)}
        stages = [g for out in pair for g in panel.original_slots[out]]
        times = [panel.skeleton_cuts[g-1] for g in stages]
        nearby = [v for v in eligible if any(b[v] <= g+2 and e[v] >= g-2 for g in times)]
        short = sorted(nearby,key=lambda v:(v not in hot,-r[v], e[v]-b[v],v))
        cut = min(times)
        long = sorted(nearby,key=lambda v:(-r[v], -tiers[v], abs(b[v]-cut),v))
        neighbors[pair] = list(dict.fromkeys(short[:9]+long[:8]))
        jobs.append((pair,()))
    additions = [(out,(v,)) for out in pairs[:14] for v in neighbors[out]]
    rng.shuffle(additions)
    if args.mode == 'pair':
        old_order = [(out, extra) for out in pairs[:14]
                     for extra in combinations(neighbors[out][:7], 2)]
        rng.shuffle(old_order)
        additions = [((6,10), tuple(items)) for items in
                     ((117,118), (118,122), (128,141), (117,118,122), (118,128,141),
                      (117,118,122,128,141), (64,65,128), (128,141,159), (112,128,141))]
        random_jobs = [(out,extra) for out in pairs[:18]
                       for extra in combinations(neighbors[out][:7],2)]
        rng.shuffle(random_jobs)
        additions += random_jobs
        jobs = []
    if args.mode in ('wide', 'balanced'):
        additions = [((6,10), v) for v in
                     ((117,118,122,128,141,159), (112,117,118,128,141),
                      (112,122,126,128,141,159), (118,122,128,141))]
        preferred = pairs[:23]
        for _ in range(360):
            out = rng.choice(preferred if rng.random()<.7 else pairs)
            pool = neighbors[out]
            size = rng.choices((2,3,4,5,6),(7,13,8,3,1))[0]
            if len(pool)>=size:
                additions.append((out, tuple(rng.sample(pool,size))))
        jobs = jobs[:23]
        jobs = jobs + list(dict.fromkeys((out,tuple(sorted(v))) for out,v in additions))
    else:
        jobs += additions
    inp = WORK/(args.prefix+'.input')
    best = 665
    best_ir = None
    for k,(out,extra) in enumerate(jobs):
        if time.monotonic() > deadline:
            break
        panel = panels[out]
        extra = sorted(extra,key=lambda v:(b[v],v))
        if any(panel.semantic[v][0]=='C' and panel.semantic[v][1] in out for v in extra):
            continue
        encode(panel,extra,inp)
        need_balanced = 0
        if args.mode == 'balanced':
            linear = [j for j,c in enumerate(out)
                      if any(m.bit_count() == 3 for m in panel.original_masks[c])]
            if not linear:
                continue
            need_balanced = 1 << rng.choice(linear)
        cmd = [str(WORK/'tier_forest'), str(inp), str(args.width), str(args.cutoff),
               str(184+k), '.035', '1', '-1', str(need_balanced)]
        try:
            p = subprocess.run(cmd, capture_output=True, text=True, timeout=args.job_seconds,
                               check=True)
        except subprocess.TimeoutExpired:
            print(out,extra,'timeout',flush=True)
            totals['timeout']+=1
            continue
        msg = p.stderr.strip()
        kind = ('complete' if msg.endswith(' 1') else 'trimmed')+' '+msg.split()[0]
        totals[kind] += 1
        print(out,extra,msg,flush=True)
        for line in p.stdout.splitlines():
            score,exact,ir,metrics,moves = replay(panel,extra,line)
            available[score]+=1
            rank = (score, *metrics[:2])
            if score<best or score==best and (best_ir is None or rank<best_ir):
                best=score
                best_ir=rank
                (WORK/(args.prefix+'_best.ir')).write_text(ir)
                print('new witness',out,extra,score,exact,metrics,moves,flush=True)
                (WORK/(args.prefix+'_witness.txt')).write_text(
                    f'{args.anchor} {out} {extra}\n'+line+'\n')
        if best < 665:
            break
    print('counts',dict(totals),'scores',dict(available),flush=True)


if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--anchor', type=Path,default=WORK/'control.ir')
    p.add_argument('--prefix', default='sweep')
    p.add_argument('--seconds',type=float,default=100)
    p.add_argument('--job-seconds',type=float,default=3)
    p.add_argument('--cutoff',type=int,default=664)
    p.add_argument('--width',type=int,default=14000)
    p.add_argument('--mode',choices=('single','pair','wide','balanced'),default='single')
    run(p.parse_args())
