from search import *
from stage import move_copy_candidates

def active_set(prog):
    degree={i:1 for i in range(32)}
    active=set()
    for op in prog.ops:
        if op.code=='copy':
            degree[op.dest]=degree[op.srcs[0]]
        elif op.code=='mul':
            degree[op.dest]=2
        else:
            degree[op.dest]=max(degree[s] for s in op.srcs)
            if degree[op.dest]==1:
                active.add(op.dest)
        if any(s in active for s in op.srcs):
            active.add(op.dest)
    for op in reversed(prog.ops):
        if op.dest in active:
            active.update(op.srcs)
    return active

def relocate(ops, active, rng):
    by_value={op.dest:op for op in ops}
    pivot=rng.choice([op for op in ops if op.dest in active])
    group={pivot.dest}
    consumers=defaultdict(list)
    for op in ops:
        for src in op.srcs:
            consumers[src].append(op.dest)
    pending=[pivot.dest]
    goal=rng.choice([1,1,2,2,3,4,5,7])
    while pending and len(group)<goal:
        value=pending.pop()
        nearby=[v for v in (*by_value[value].srcs,*consumers[value]) if v in by_value and v not in group]
        rng.shuffle(nearby)
        for v in nearby:
            if rng.random()<.6:
                group.add(v)
                pending.append(v)
                if len(group)>=goal: break
    moved=[op for op in ops if op.dest in group]
    rest=[op for op in ops if op.dest not in group]
    pos={op.dest:i for i,op in enumerate(rest)}
    low=1+max((pos.get(s,-1) for op in moved for s in op.srcs if s not in group),default=-1)
    high=min((pos[v] for s in group for v in consumers[s] if v not in group),default=len(rest))
    if low>high:
        return None
    idx=next(i for i,op in enumerate(ops) if op.dest in group)
    radius=rng.choice([1,2,4,8,16,32])
    target=max(low,min(high,idx+rng.randint(-radius,radius)))
    trial=rest[:target]+moved+rest[target:]
    return trial if trial!=ops else None

def run(file,seed,seconds):
    rng=random.Random(seed)
    start=time.monotonic()
    prog,_=parse_ir_to_ssa(Path(file).read_text())
    exact_ir,best,ex=measure(prog,limit=5)
    save=Path(f'work/bundle_{seed}.ir')
    save.write_text(exact_ir)
    print('seed',best,ex,flush=True)
    visited={}
    stats=Counter()
    while time.monotonic()-start<seconds:
        cur=prog
        cur_cost=best
        active=active_set(cur)
        for step in range(180):
            if time.monotonic()-start>=seconds:
                break
            if rng.random()<.10:
                candidates=list(move_copy_candidates(cur))
                if not candidates:
                    continue
                _, trial=rng.choice(candidates)
                stats['copy']+=1
            else:
                moved=relocate(cur.ops,active,rng)
                if moved is None:
                    continue
                trial=SSAProgram(moved,cur.outputs)
                stats['bundle']+=1
            trial=canonicalize_ssa(trial)
            key=tuple(trial.ops),trial.outputs
            if key in visited:
                value=visited[key]
                ir=None
            else:
                ir,value,exact=measure(trial,limit=.35)
                visited[key]=value
                stats['exact']+=exact
                stats['scored']+=1
            if ir and value<best:
                best=value
                prog=trial
                save.write_text(ir)
                print('best',best,exact,breakdown(ir),flush=True)
            temp=3.5*(.10**(step/179))
            if value<=cur_cost or rng.random()<math.exp((cur_cost-value)/temp):
                cur,cur_cost=trial,value
                active=active_set(cur)
    print('done',best,dict(stats),flush=True)
if __name__=='__main__':
    run(sys.argv[1],int(sys.argv[2]),float(sys.argv[3]))
