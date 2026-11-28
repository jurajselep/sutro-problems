"""Feedback loop: learn exact duals for low-ranked schedules, then check survivors."""
import argparse
import collections
import hashlib
import json
import math
from pathlib import Path
import random
import subprocess
import time
import warnings

import dual
from scipy.optimize import OptimizeWarning

def record(path, **row):
    with path.open('a') as f:
        print(json.dumps(row),file=f,flush=True)

def run(args):
    warnings.filterwarnings("ignore",category=OptimizeWarning,message="Unrecognized options detected.*")
    start=time.monotonic()
    work=args.directory
    work.mkdir(parents=True,exist_ok=True)
    pg,_=dual.ea.parse_ir_to_ssa(args.seed.read_text())
    dual.init(pg,work)
    seen={}
    attempts=work/'checks.jsonl'; screens=work/'screens.jsonl'
    for file in (attempts,screens):
        file.write_text('')
    rng=random.Random(419)
    executable=work/'screen'
    source=Path(__file__).with_name('screen.rs')
    subprocess.run(['rustc','--edition=2021','-O',str(source),'-o',str(executable)],check=True)
    record(screens,seed_sha256=hashlib.sha256(args.seed.read_bytes()).hexdigest(),source_sha256=hashlib.sha256(source.read_bytes()).hexdigest())
    for cycle in range(args.cycles):
        if time.monotonic()-start>args.seconds: break
        st=time.monotonic()
        out=subprocess.run([str(executable),str(work),str(args.maxlen),str(args.pool)],text=True,capture_output=True,check=True)
        lines=[list(map(int,line.split())) for line in out.stdout.splitlines()]
        uniq=[(row[0],tuple(row[1:])) for row in lines if tuple(row[1:]) not in seen]
        record(screens,cycle=cycle,summary=out.stderr.strip(),total_rust_seconds=time.monotonic()-st,returned=len(lines),unvisited=len(uniq))
        print(out.stderr.strip(),flush=True)
        if not uniq: break
        batch=uniq[:args.batch//2]
        tail=uniq[len(batch):]
        if tail:
            # Stratify the remaining half across the full range of parent bounds.
            step=len(tail)/max(1,args.batch-len(batch))
            for k in range(min(len(tail),args.batch-len(batch))):
                i=int(k*step); j=min(len(tail),max(i+1,int((k+1)*step)))
                batch.append(tail[rng.randrange(i,j)])
        added=0; best=math.inf; report=[]
        for prior,coords in batch:
            if time.monotonic()-start>args.seconds:break
            jobs=[coords[:3],coords[3:]]
            order=dual.order_of(len(pg.ops),jobs)
            exact,pr,sol=dual.solve(pg,order)
            assert prior<=sol.fun*dual.SCALE+1e-5
            needs_check=exact<=665*dual.SCALE
            check=dual.check(pg,work,order) if needs_check else None
            seen[coords]=exact
            record(attempts,cycle=cycle,coords=coords,screen_bound=prior/dual.SCALE,relaxation=sol.fun,checked_dual=exact/dual.SCALE,integer_oracle=check)
            best=min(best,sol.fun)
            if check and check[1] and check[0]<666:
                print('witness',check[0],flush=True);return
            report.append((exact-prior,exact,coords,pr))
        # Select different sites for each added dual; stop adding prices at the preset cap.
        occupied=set()
        for _,_,coords,pr in sorted(report, key=lambda r:(-r[0],r[1],r[2])):
            blocks=(coords[0]//12,coords[3]//12)
            if blocks in occupied:continue
            occupied.add(blocks)
            if cycle*args.add+added>=args.max_duals-1:break
            dual.save_prices(work/'prices',pr);added+=1
            if added>=args.add:break
        print(f'cycle={cycle} checks={len(seen)} min_full_LP={best} price_vectors_added={added}',flush=True)
    print(f'wall_s={time.monotonic()-start:.3f} independent_LPs={len(seen)}',flush=True)
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('seed',type=Path);parser.add_argument('directory',type=Path)
    parser.add_argument('--maxlen',type=int,default=8);parser.add_argument('--pool',type=int,default=1200)
    parser.add_argument('--batch',type=int,default=24);parser.add_argument('--cycles',type=int,default=8)
    parser.add_argument('--add',type=int,default=3);parser.add_argument('--max-duals',type=int,default=25)
    parser.add_argument('--seconds',type=int,default=110)
    run(parser.parse_args())
