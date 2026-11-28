"""Find and replay a one-bit disjunction for the origin's residual 668 LP bound."""
import json
from pathlib import Path
import sys

import fixed
import highs_solver

original = highs_solver.dual_bound
path = Path(__file__).with_name('origin-branch.json')

def split(model, seconds, certificate=None):
    if '--verify' in sys.argv:
        i, children = json.loads(path.read_text())
    else:
        _, _, solution = original(model, seconds, expose_solution=True)
        choices = sorted((i for i,v in enumerate(solution) if 1e-6 < v < 1-1e-6),
                         key=lambda i: abs(solution[i]-0.5))
        for i in choices[:50]:
            children = []
            for bit in (0,1):
                child = model.clone()
                child.add(child.get_bool_var_from_proto_index(i)==bit)
                bound, cert = original(child, seconds)
                children.append(cert)
                if bound is None or bound < 669:
                    break
            if len(children)==2 and bound is not None and bound>=669:
                path.write_text(json.dumps([i,children],separators=(',',':'))+'\n')
                break
        else:
            return None,None
    for bit,cert in enumerate(children):
        child = model.clone()
        child.add(child.get_bool_var_from_proto_index(i)==bit)
        bound,_ = original(child, seconds, cert)
        assert bound>=669
        print(i,model.proto.variables[i].name,bit,bound,flush=True)
    return 669,None

highs_solver.dual_bound = split
fixed.solve((85,85),'no-slow',None,2,4,'dual')
