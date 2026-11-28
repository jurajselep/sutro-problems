"""Search cuts by jointly mutating the four residual trees and tile timing."""
from tile import *
from dataclasses import dataclass
from collections import Counter
import json
import time
import math

orders = [(p, s) for s in range(2) for p in it.permutations(range(4))
          if p[0] < p[1] and (s == 0 or (p[2] < p[3] and p[0] < p[2]))]
kinds = ('winograd', 'winograd_alt', 'winograd_transpose', 'winograd_transpose_alt')
orig_form = ((0,1,2,3),0)

@dataclass(frozen=True)
class Config:
    flip: tuple
    kind: str
    forms: tuple
    offsets: tuple
    routes: tuple

def run(tile_index, seed, seconds):
    rng = random.Random(seed)
    start = time.monotonic()
    filename = Path(f'work/sweep{seed}.ir')
    scored = {}
    best = 10000
    stats = Counter()
    new_len = len(context(tile_index,(0,0,0),kinds[0],(orig_form,)*4)[1])

    def evaluate(cfg):
        nonlocal best
        old,new = context(tile_index,cfg.flip,cfg.kind,cfg.forms)
        if len(new) != len(cfg.offsets):
            raise AssertionError(len(new))
        input_arcs = [(o.dest,s) for o in new for s in o.srcs if s < 32]
        routes = dict(zip(input_arcs,cfg.routes))
        prog = planned(old,new,cfg.offsets,routes)
        key = tuple(prog.ops),prog.outputs
        if key in scored:
            return scored[key]
        ir,score,exact = measure(prog,limit=.3)
        scored[key] = score
        stats['evaluated']+=1
        stats['exact']+=exact
        if ir and score < best:
            filename.write_text(ir)
            filename.with_suffix('.json').write_text(json.dumps(cfg.__dict__))
            best = score
            stats['improvements']+=1
            print('best',score,exact,stats['evaluated'],cfg,flush=True)
        return score

    elite = []
    for flip, kind, offset in it.product(it.product(range(2),repeat=3),kinds,(-75,-48,-28,-12,0)):
        if time.monotonic()-start >= seconds:
            break
        cfg = Config(flip,kind,(orig_form,)*4,(offset,)*new_len, (0,)*16)
        elite.append((evaluate(cfg),cfg))
    elite.sort(key=lambda entry: entry[0])
    while time.monotonic()-start < seconds:
        score,cfg = rng.choice(elite[:min(10,len(elite))])
        for step in range(140):
            if time.monotonic()-start >= seconds:
                break
            flip,kind,forms,offsets,routes = cfg.flip,cfg.kind,list(cfg.forms),list(cfg.offsets),list(cfg.routes)
            for _ in range(rng.choices((1,2,3),(7,2,1))[0]):
                action = rng.randrange(12)
                if action < 3:
                    forms[rng.randrange(4)] = rng.choice(orders)
                elif action < 8:
                    j = rng.randrange(new_len)
                    offsets[j] += rng.choice((-20,-10,-5,-2,2,5,10,20))
                elif action == 8:
                    dx = rng.choice((-16,-8,-4,4,8,16))
                    a,b = sorted(rng.sample(range(new_len+1),2))
                    offsets[a:b] = [x+dx for x in offsets[a:b]]
                elif action < 11:
                    routes[rng.randrange(len(routes))] = rng.randrange(3)
                else:
                    if rng.randrange(2):
                        flip = tuple(f if j != (step % 3) else 1-f for j,f in enumerate(flip))
                    else:
                        kind = rng.choice(kinds)
            trial = Config(flip,kind,tuple(forms),tuple(offsets),tuple(routes))
            value = evaluate(trial)
            temp = 2.5*(.16**(step/139))
            if value <= score or rng.random() < math.exp((score-value)/temp):
                cfg,score = trial,value
                if score <= elite[min(9,len(elite)-1)][0] and all(cfg != other for _,other in elite[:10]):
                    elite.append((score,cfg))
                    elite.sort(key=lambda entry: entry[0])
                    del elite[15:]
    print('done',best,dict(stats),flush=True)

if __name__ == '__main__':
    run(int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]))
