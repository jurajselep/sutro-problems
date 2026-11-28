from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from time import perf_counter
import json
import subprocess
import sys

work = Path(__file__).resolve().parent
swarm = work.parents[2]
sys.path.insert(0, str(swarm.parent))
from matmul import _parse, score_4x4

def identify(text):
    inputs, ops, _ = _parse(text)
    memory = {address: (i, -1) for i, address in enumerate(inputs)}
    products, routes = [], {}
    for instruction, (op, operands) in enumerate(ops):
        dest, *src = operands
        if op != 'copy' and len(src) == 1:
            src.insert(0, dest)
        if op == 'copy':
            owner, _ = memory[src[0]]
            memory[dest] = (owner, instruction)
        elif op == 'mul':
            a, b = sorted(memory[address] for address in src)
            row, inner = divmod(a[0], 4)
            inner_b, col = divmod(b[0] - 16, 4)
            assert inner == inner_b
            key = row, inner, col
            products.append(key)
            routes[key] = a[1], b[1]
            memory[dest] = (-1, -1)
        else:
            memory[dest] = (-1, -1)
    axis_patterns = []
    for axis in zip(*products):
        labels = {}
        axis_patterns.append(tuple(labels.setdefault(value, len(labels)) for value in axis))
    return products, routes, tuple(sorted(axis_patterns))

def evaluator(path):
    cmd = [str(swarm / '.venv/bin/python'), str(swarm / '.locked_eval/evaluator.py'),
           '--mode', 'ub', '--ir', str(path)]
    began = perf_counter()
    result = subprocess.run(cmd, capture_output=True, text=True, check=True)
    return {'seconds': perf_counter() - began, 'evaluator': json.loads(result.stdout)}

if __name__ == '__main__':
    if sys.argv[1:] == ['seeds']:
        all_seeds = {}
        for family in ['incumbent', 'a-adjoint', 'b-adjoint']:
            content = (work / f'{family}.ir').read_text()
            all_seeds[family] = identify(content)
            print(family, score_4x4(content), sha256(content.encode()).hexdigest())
        for (left, (lprod, lroute, lsym)), (right, (rprod, rroute, rsym)) in combinations(all_seeds.items(), 2):
            counts = Counter(l != r for l, r in zip(lprod, rprod))
            print(left, right, 'differing_mul_positions', counts[True],
                  'differing_capture_cuts', sum(lroute[k] != rroute[k] for k in lroute),
                  'same_order_modulo_axis_and_coordinate_permutation', lsym == rsym)
    else:
        for argument in sys.argv[1:]:
            path = Path(argument)
            print(json.dumps({'file': str(path), **evaluator(path)}))
