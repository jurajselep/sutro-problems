"""Verify and describe the strongest actual frontier witnesses."""
import importlib.util
import json
from pathlib import Path
import sys

from frontier import W, Seed, ea
from window import identity

p = W.parents[2]/'.locked_eval'/'evaluator.py'
s = importlib.util.spec_from_file_location('locked_evaluator',p)
evaluator = importlib.util.module_from_spec(s)
s.loader.exec_module(evaluator)


def cost_parts(ir):
    _,ops,outs=ea.mm._parse(ir)
    out = {'exit':sum(ea.addr_cost(v) for v in outs)}
    for op,operands in ops:
        if op!='copy' and len(operands)==2:
            operands=(operands[0],*operands)
        out[op]=out.get(op,0)+sum(ea.addr_cost(v) for v in operands[1:])
    return out


def describe(ir, base_ir):
    trial,base=Seed(ir),Seed(base_ir)
    changed_trees=[]
    def shape(seed,v):
        o=seed.ops[v]
        if o.code=='mul':
            a,b=(seed.roots[s] for s in o.srcs)
            return f'p{min(a,b)%4}'
        return '('+'+'.join(sorted(shape(seed,s) for s in o.srcs))+')'
    for idx,(old,new) in enumerate(zip(base.pg.outputs,trial.pg.outputs)):
        if shape(trial,new)!=shape(base,old):
            changed_trees.append((divmod(idx,4),shape(base,old),shape(trial,new)))
    def muls(s):
        return [next(iter(identity(s,o.dest))) for o in s.pg.ops if o.code=='mul']
    return dict(check=evaluator.independent_verify_ir(ir),costs=cost_parts(ir),
                mul_order_changed=muls(base)!=muls(trial),trees=changed_trees)


if __name__=='__main__':
    for file in map(Path,sys.argv[1:]):
        name='outer' if 'outer' in file.name else 'incumbent'
        print(json.dumps(dict(file=str(file),**describe(file.read_text(),(W/(name+'.ir')).read_text()))))
