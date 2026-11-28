"""Translate snapshot 617's generated Nat certificates to reflected affine trees."""
from collections import Counter
from itertools import product
from pathlib import Path
import re
from time import monotonic

root = Path(__file__).resolve().parents[1]
path = Path('Matmul4x4/Proofs/Component449.lean')
snapshot = next(root.parents[1].glob('snapshots/snap_0617*/lean'))
src = (snapshot / path).read_text()
fields = (snapshot / path.with_name('Floor449Census.lean')).read_text()
variables = 'c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G vertices'.split()
dimension = len(variables)

def affine(expr):
    expr = expr.replace(' ', '')
    parts = re.findall(r'[+-]?[^+-]+', expr)
    coeff = [0] * (dimension + 1)
    for p in parts:
        sign = -1 if p.startswith('-') else 1
        p = p.lstrip('+-')
        if p.isdecimal():
            coeff[0] += sign * int(p)
        else:
            k, _, x = p.rpartition('*')
            coeff[1 + variables.index(x)] += sign * int(k or '1')
    return tuple(coeff)

def inequality(s):
    lhs, rhs = s.split('≤')
    return tuple(b-a for a,b in zip(affine(lhs), affine(rhs)))

relations = {f'h.{key}': val
            for key, val in re.findall(r'^  (\w+) : ([^→∨∧\n]+)$', fields.split("  overlap")[0], re.M) if key != "hcap"}
relations['cap388'] = 'n₁+n₄+m₄+q₄+t₀+prod+q₁+e₄+r₉ ≤ 388'
relations['component'] = '22*vertices + 1800 ≤ 30*n₀ + 30*m₄ + 26*prod + 30*d'
for x in variables:
    relations[f'(Nat.zero_le {x})'] = '0 ≤ '+x
premises = {k:inequality(v) for k,v in relations.items()}
original = {inequality(v):v for v in relations.values()}

def case(text):
    d = dict(p.split(':') for p in text.split(';'))
    original.update((inequality(v),v) for v in d.values())
    return {k: inequality(v) for k,v in d.items()}

cases = [
    [case(f'hqa:q₄≤{i};hqb:{i}≤q₄;hqov:{a}≤3*n₄+m₄;hqfinal:{b}≤n₄+m₄')
     for i,a,b in [(0,96,43),(1,95,42),(2,92,39)]] + [case('hqa:3≤q₄')],
    [case('hp0:40≤prod'), case('hp1:121≤H')],
    [case('hca:2*H+29≤m₄+t₀+2*prod'),case('hcb:2*H≤n₀+m₄+4*prod+36')],
    [case('hcc:2*H+55≤c+t₀+2*prod+r₉'),case('hcd:2*H≤c+n₀+4*prod+r₉+10')],
    [case('outside:3*c+G+152≤4*prod;large:39≤prod'),case('surplus:5*c+485≤4*H')],
    [case('psmall:prod≤38;strong:22*vertices+1810≤30*n₀+30*m₄+26*prod+30*d'),
     case('pbig:39≤prod')]
]

def parse_sum(s):
    tokens = re.findall(r'Nat\.(?:add_le_add|mul_le_mul_left)|\(Nat.zero_le \w+\)|[\w.]+', s)
    def go(it, w=1):
        key = next(it)
        if key == 'Nat.add_le_add':
            return go(it,w) + go(it,w)
        if key == 'Nat.mul_le_mul_left':
            return go(it,w*int(next(it)))
        return [(key,w)]
    it = iter(tokens)
    result = go(it)
    assert next(it,None) is None
    return result

header, body = src.split('  all_goals rcases psplit with ⟨psmall,strong⟩|pbig\n')
body, tail = body.split('\ntheorem cost_ge_450')
pending = iter([s.strip().removeprefix('· ') for s in body.splitlines() if s.strip()])
used = set()
def parse_tree(env):
    line = next(pending)
    if line.startswith('have impossible := '):
        weights = parse_sum(line.split(' := ',1)[1])
        assert next(pending) == 'omega'
        used.update(k for k,_ in weights if k in premises)
        return weights
    m = re.fullmatch(r'by_cases (cutLo\d+) : (\w+) ≤ (\d+)',line)
    lo,x,bound = m.groups()
    hi = lo.replace('Lo','Hi')
    left = parse_tree([lo,*env])
    assert next(pending) == f'have {hi} : {int(bound)+1} ≤ {x} := by omega'
    return (x, int(bound), lo, hi, left, parse_tree([hi,*env]))

def lean_int(i):
    return str(i) if i >= 0 else f'({i})'

def lean_row(row):
    coeff = list(row[1:])
    while coeff and not coeff[-1]:
        coeff.pop()
    return f'({lean_int(row[0])}, [{", ".join(map(str, coeff))}])'

distinct = set()
count = Counter()
def emit(tree, env, branch):
    if isinstance(tree,list):
        vec = tuple(sum(w*branch[k][i] for k,w in tree) for i in range(dimension+1))
        assert vec[0] < 0 and not any(vec[1:]), (tree, vec)
        distinct.add(tuple(sorted((branch[k], w) for k,w in tree)))
        count['leaves'] += 1
        return '.close ['+', '.join(f'({env.index(k)},{w})' for k,w in tree)+']'
    x,b,lo,hi,left,right = tree
    count['splits'] += 1
    return f'.split {variables.index(x)} {b} ({emit(left, [lo,*env], branch|{lo:inequality(f"{x}≤{b}")})}) ({emit(right, [hi,*env], branch|{hi:inequality(f"{b+1}≤{x}")})})'

t0 = monotonic()
choices = [dict(item for group in selection for item in group.items()) for selection in product(*cases)]
trees = [parse_tree(env) for env in choices]
assert next(pending,None) is None
base = {k:v for k,v in premises.items() if k in used}
names = {row: f'r{i}' for i,row in enumerate(dict.fromkeys([*base.values(), *(r for e in choices for r in e.values())]))}
definitions = ['open AffineCertificate']+[f'private def {name} : Row := {lean_row(row)}' for row,name in names.items()]
base_names = ', '.join(names[r] for r in base.values())
definitions.append(f'private def baseRows : List Row := [{base_names}]')
calls = []
for i,(tree,env) in enumerate(zip(trees,choices)):
    rows = ' :: '.join(names[row] for row in env.values())+' :: baseRows'
    definitions.append(f'private def tree{i} : Tree :=\n  '+emit(tree,[*env,*base],base|env))
    definitions.append(f'private theorem checked{i} : tree{i}.check ({rows}) [] = true := rfl')
    proof = 'baseValid'
    for key,row in reversed(list(env.items())):
        proof = f'(Valid.cons ({names[row]}_valid {key}) {proof})'
    calls.append(f'  · exact tree{i}.sound xs _ checked{i} {proof}')
xs = '  let xs : List Int := ['+', '.join(f'({v} : Int)' for v in variables)+']'
def relation(row):
    pos, neg = [], []
    for x,w in zip(['',*variables],row):
        if w:
            (pos if w>0 else neg).append(str(abs(w)) if not x else
                                          (x if abs(w)==1 else f'{abs(w)}*{x}'))
    return ' + '.join(neg or ['0'])+' ≤ '+' + '.join(pos or ['0'])

valid_lemmas = '\n'.join(
    f'  have {name}_valid (premise : {original[row]}) : 0 ≤ eval xs {name} := by\n'
    f'    simp only [eval, dot, xs, {name}, List.headD, List.tail]\n'
    '    omega'
    for row,name in names.items())

proof = '(valid_nil xs)' 
for key,row in reversed(list(base.items())):
    proof = f'(Valid.cons ({names[row]}_valid {key})\n      {proof})'
intro = f'{xs}\n{valid_lemmas}\n  have baseValid : Valid xs baseRows :=\n    {proof}\n'
before, splits = header.split('  rcases qsplit',1)
start, stmt = before.split('set_option maxHeartbeats',1)
content = ('import Matmul4x4.Proofs.AffineCertificate\n'+start+'\n'+'\n'.join(definitions)+'\n\n'
           +'set_option maxHeartbeats'+stmt+intro+'  rcases qsplit'+splits
           +'  all_goals rcases psplit with ⟨psmall,strong⟩|pbig\n'
           +'\n'.join(calls)+'\n\ntheorem cost_ge_450'+tail)
(root/'candidate/lean'/path).write_text(content)
path_count = len(distinct)
print(dict(count, unique=path_count, trees=len(trees), wall=monotonic()-t0))
