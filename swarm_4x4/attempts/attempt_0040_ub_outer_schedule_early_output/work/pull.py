"""Pull output tails through the surrounding outer-product schedule."""
import argparse
from early import ea, BASE, W, run

def pulls(pg, cutoff, width, max_size, min_size=1):
    pos = {op.dest:i for i,op in enumerate(pg.ops)}
    for c, v in enumerate(pg.outputs):
        old = pos[v]
        for new in range(max(0, old-width), old):
            needed = set()
            def visit(value):
                i = pos.get(value, -1)
                if i >= new and i not in needed:
                    needed.add(i)
                    for src in pg.ops[i].srcs:
                        visit(src)
            visit(v)
            if not min_size <= len(needed) <= max_size:
                continue
            tail = sorted(needed)
            if tail == list(range(new, old+1)):
                continue
            ops = pg.ops[:new] + [pg.ops[i] for i in tail]
            ops.extend(op for i,op in enumerate(pg.ops[new:],new) if i not in needed)
            yield dict(output=c, old=old+1, new=new+len(tail), pulled=[i+1 for i in tail]), ea.SSAProgram(ops, pg.outputs), cutoff

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--workers', type=int, default=4)
    p.add_argument('--width', type=int, default=44)
    p.add_argument('--max-size', type=int, default=8)
    p.add_argument('--cutoff', type=int, default=671)
    p.add_argument('--seed')
    p.add_argument('--label', default='pull')
    args = p.parse_args()
    pg = BASE if not args.seed else ea.parse_ir_to_ssa((W/args.seed).read_text())[0]
    run(pulls(pg, args.cutoff,args.width,args.max_size,2),args.label,args.workers)
