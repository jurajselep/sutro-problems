"""Search the surviving (39,43,0) family for a rank-only tagged control."""
from ast import literal_eval
from itertools import combinations
from pathlib import Path
from importlib.util import spec_from_file_location, module_from_spec
from ortools.sat.python import cp_model
from dual_image import T, parity, check
import json

WORK = Path(__file__).resolve().parent
P, D = 39, 43
LEAVES, JOINTS = 2 * (D - P), 2 * P - D

def solver(seconds):
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = seconds
    s.parameters.num_search_workers = 1
    s.parameters.random_seed = 211
    return s

def main():
    old = next(WORK.parent.parent.glob('attempt_0153_*')) / 'work' / 'match.py'
    spec = spec_from_file_location('old_match', old)
    match = module_from_spec(spec)
    spec.loader.exec_module(match)
    model = cp_model.CpModel()
    leaves = {t: model.new_int_var(0, LEAVES, f'L{t}') for t in T}
    joint = {r: model.new_int_var(0, JOINTS, str(r)) for r in combinations(T, 2)}
    model.add(sum(leaves.values()) == LEAVES)
    model.add(sum(joint.values()) == JOINTS)
    for t in T:
        k = model.new_int_var(0, P, f'M{t}')
        model.add(leaves[t] + sum(v for r, v in joint.items() if t in r) == 2*k)
    for f in T:
        model.add(sum(v * parity(t & f) for t, v in leaves.items()) +
                  sum(v * (parity(a & f) | parity(b & f)) for (a, b), v in joint.items())
                  == 32 + 2 * (f in (1, 2)))
    variables = list(leaves.values()) + list(joint.values())
    for probe in range(16):
        s = solver(3)
        status = s.solve(model)
        if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            print(probe, s.status_name(status), flush=True)
            break
        h = dict(D=D, P=P, leaf={t: s.value(v) for t, v in leaves.items() if s.value(v)},
                 joint={str(r): s.value(v) for r,v in joint.items() if s.value(v)})
        out = match.solve(h, 3, 211 + probe)
        print(probe, out['status'], out.get('ranks'), flush=True)
        if out['status'] == 'WITNESS':
            result = check(D, out['edges'])
            (WORK / 'frontier_rank_only.json').write_text(json.dumps(
                dict(histogram=h, result=result, **out), indent=2) + '\n')
            break
        model.add_forbidden_assignments(variables, [[s.value(v) for v in variables]])

if __name__ == '__main__':
    main()
