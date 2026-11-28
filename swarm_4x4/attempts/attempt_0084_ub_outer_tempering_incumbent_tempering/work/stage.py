from search import *

def move_copy_candidates(program):
    readers=defaultdict(list)
    for i,op in enumerate(program.ops):
        for s in set(op.srcs):
            readers[s].append(i)
    linear=set(range(32))
    changed=set()
    for op in program.ops:
        if op.code=='copy':
            if op.srcs[0] in linear:
                linear.add(op.dest)
        elif op.code in ('add','sub') and all(s in linear for s in op.srcs):
            linear.add(op.dest)
            changed.add(op.dest)
    for op in program.ops:
        if op.code=='mul' and any(s in changed for s in op.srcs):
            changed.add(op.dest)
        elif op.code in ('add','sub') and any(s in changed for s in op.srcs):
            changed.add(op.dest)
    touches=changed|{s for op in program.ops if op.dest in changed for s in op.srcs}
    src_group={}
    for op in program.ops:
        if op.code=='copy':
            src_group[op.dest]=src_group.get(op.srcs[0],op.srcs[0])
    touched_groups={src_group.get(v,v) for v in touches}
    for op in program.ops:
        if op.code!='copy' or op.dest in program.outputs:
            continue
        if src_group[op.dest] not in touched_groups:
            continue
        o=op.dest; a=op.srcs[0]
        for subset in [readers[o]]+[[i] for i in readers[o]]:
            if not subset:
                continue
            indices=set(subset)
            yield ('bypass',o,tuple(subset)), SSAProgram([
                SSAOp(current.code,current.dest,tuple(a if s==o else s for s in current.srcs)) if i in indices else current
                for i,current in enumerate(program.ops)
            ],program.outputs)
    fresh=32+len(program.ops)
    for v in sorted(touches):
        rs=readers[v]
        if len(rs)<2:
            continue
        for start in range(len(rs)-1):
            for end in range(start+2,len(rs)+1):
                subset=rs[start:end]
                if subset[-1]-subset[0]>45:
                    break
                indices=set(subset)
                order=[]
                for i,op in enumerate(program.ops):
                    if i==subset[0]:
                        order.append(SSAOp('copy',fresh,(v,)))
                    if i in indices:
                        op=SSAOp(op.code,op.dest,tuple(fresh if s==v else s for s in op.srcs))
                    order.append(op)
                yield ('stage',v,tuple(subset)), SSAProgram(order,program.outputs)

def main(path,seed,seconds):
    start=time.monotonic()
    rng=random.Random(seed)
    prog,_=parse_ir_to_ssa(Path(path).read_text())
    ir,best,exact=measure(prog)
    count=Counter()
    print('seed',best,exact,flush=True)
    dest=Path(f'work/stage_{seed}.ir')
    dest.write_text(ir)
    for round_idx in range(12):
        frontier=list(move_copy_candidates(prog))
        rng.shuffle(frontier)
        win=None
        for action,trial in frontier:
            if time.monotonic()-start>=seconds: break
            trial=canonicalize_ssa(trial)
            ir,score,exact=measure(trial,cutoff=best,limit=.5)
            count[action[0]]+=1
            if ir and score<best:
                best=score
                win=trial
                dest.write_text(ir)
                print('best',round_idx,best,exact,action,breakdown(ir),flush=True)
        if win is None: break
        prog=win
    print('done',best,dict(count),flush=True)
if __name__=='__main__':
    main(sys.argv[1],int(sys.argv[2]),float(sys.argv[3]))
