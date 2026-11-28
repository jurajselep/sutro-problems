"""Reflect the arithmetic case trees from the checked attempt 627."""
from collections import Counter
from pathlib import Path
from time import monotonic
import re
import shutil

root = Path(__file__).resolve().parents[1]
source = next(root.parent.glob('attempt_0627*/candidate/lean/Matmul4x4/Proofs'))
out = root / 'candidate/lean/Matmul4x4/Proofs'
variables = 'c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g vertices'.split()
vargs = ' '.join(variables)
dim = len(variables)
counts = Counter()
seen = set()
row_names = {}

def coeffs(expr):
    coeff = [0]*(dim+1)
    for p in re.findall(r'[+-]?[^+-]+', expr.replace(' ','').replace('(', '').replace(')', '')):
        sign = -1 if p.startswith('-') else 1
        p = p.lstrip('+-')
        if p.isdecimal():
            coeff[0] += sign*int(p)
        else:
            k, _, x = p.rpartition('*')
            coeff[1+variables.index(x)] += sign*int(k or '1')
    return tuple(coeff)

def lean_int(i):
    return str(i) if i >= 0 else f'({i})'

def lean_row(row):
    coeffs = list(row[1:])
    while coeffs and not coeffs[-1]:
        coeffs.pop()
    return f'({lean_int(row[0])}, [{", ".join(map(str, coeffs))}])'

def assign_row(expr):
    row = coeffs(expr)
    if row not in row_names:
        row_names[row] = (f'a{len(row_names)}', expr)
    return row_names[row][0]

def tree(lines, rows, known, exprs):
    line = next(lines).strip().removeprefix('· ')
    if m := re.fullmatch(r'apply splitInteger (\w+) \((-?\d+)\) <;> intro (\w+)',line):
        x,b0,key = m.groups()
        b = int(b0)
        idx = variables.index(x)
        lo = tree(lines, [key,*rows], known, exprs|{key:coeffs(f'{b}-{x}')})
        hi = tree(lines, [key,*rows], known, exprs|{key:coeffs(f'{x}-{b+1}')})
        counts['splits']+=1
        return f'.split {idx} {lean_int(b)} ({lo}) ({hi})'
    if line.startswith('exact excluded '):
        triple = known[line.count('Or.inr')]
        eqs = [(variables.index(x), num) for x,num in zip(['p','c','vertices'],triple)]
        for i,b in eqs:
            x = variables[i]
            assert coeffs(f'{b}-{x}') in exprs.values() and coeffs(f'{x}-{b}') in exprs.values(), (line, x,b)
        counts['witnesses']+=1
        return '.witness ['+', '.join(f'({i},{b})' for i,b in eqs)+']'
    assert line.startswith('cutSum '), line
    parts = re.findall(r'\(weight (\d+) (\w+)\)|(\w+)',line.removeprefix('cutSum '))
    ws = [(key or atom,int(w or '1')) for w,key,atom in parts]
    vec = tuple(sum(w*exprs[k][i] for k,w in ws) for i in range(dim+1))
    assert vec[0] < 0 and not any(vec[1:]), (line,vec)
    seen.add(tuple(sorted((exprs[k], w) for k,w in ws)))
    counts['leaves'] += 1
    return '.close ['+', '.join(f'({rows.index(k)},{w})' for k,w in ws)+']'

t0 = monotonic()
outputs = {}
for p in sorted(source.glob('*FamilyCase*.lean')):
    txt = p.read_text()
    family = p.name.split('Case')[0]
    known = re.findall(r'p=(\d+) ∧ c=(\d+) ∧ vertices=(\d+)',
                       (source/f'{family}Types.lean').read_text().split('def FamilyInt')[1])
    known = [tuple(map(int,t)) for t in known]
    header,*chunks = txt.split('\ntheorem ')
    header = header.replace('Proofs.IntegerCuts','Proofs.FamilyAffineRows').replace('open Matmul4x4.Proofs.FamilyAffineRows',
                            'open Matmul4x4.Proofs.AffineCertificate Matmul4x4.Proofs.FamilyAffineRows')
    content = [header]
    for chunk in chunks:
        sig, body = chunk.split(' := by\n',1)
        body, _, trailer = body.partition('\nend ')
        binding = re.findall(r'\((\w+) : 0 ≤ ([^)]+)\)',sig)
        exprs = {k: coeffs(e) for k,e in binding}
        rows = [k for k,_ in binding]
        labels = [assign_row(e) for _,e in binding]
        lines = iter(filter(str.strip,body.splitlines()))
        code = tree(lines, rows, known, exprs)
        assert next(lines,None) is None
        form = '['+', '.join(labels)+']'
        valid = '(valid_nil xs)'
        for key,row in reversed(list(zip(rows,labels))):
            valid = f'(Valid.cons ({row}_valid {key}) {valid})'
        name = sig.split()[0]
        allowed = 'profiles' if 'excluded :' in sig else '[]'
        content.extend([f'private def cert{name} : Tree :=\n  {code}',
                        f'private theorem checked{name} : cert{name}.check {form} {allowed} = true := rfl',
                        f'theorem {sig} := by',
                        f'  let xs := familyValues {vargs}',
                        f'  have h : Valid xs {form} :=\n    {valid}',
                        f'  exact cert{name}.sound{"With" if allowed != "[]" else ""} xs _ checked{name} h'
                        + (f' (excludeProfiles {vargs} excluded)' if allowed != '[]' else '')])
        if trailer:
            content.append('end '+trailer.strip())
    profile_def = '['+', '.join(f'[(7,{a}), (0,{b}), (14,{c})]' for a,b,c in known)+']'
    profile_proof = '''private theorem excludeProfiles (VARS : Int)
    (excluded : ¬FamilyInt p c vertices) :
    ∀ eqs ∈ profiles, (∀ (e : Nat × Int), e ∈ eqs →
      value (familyValues VARS) e.1 = e.2) → False := by
  intro eqs hm he
  simp only [profiles, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with PATTERN
  all_goals
    apply excluded
    simp only [FamilyInt]
    first | solve_by_elim | skip
    have hp := he (7, _) (List.Mem.head _)
    have hc := he (0, _) (List.Mem.tail _ (List.Mem.head _))
    have hv := he (14, _) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    dsimp [familyValues, value] at hp hc hv
    simp [hp,hc,hv]
'''.replace('VARS',vargs).replace('PATTERN',' | '.join(['rfl']*len(known))).replace('    first | solve_by_elim | skip\n','')
    if any('soundWith' in line for line in content):
        content[0] += '\nprivate def profiles : List (List (Nat × Int)) := '+profile_def+'\n'+profile_proof
    outputs[p.name] = '\n\n'.join(content)+'\n'
shared = ['import Matmul4x4.Proofs.AffineCertificate',
          'namespace Matmul4x4.Proofs.FamilyAffineRows',
          'open Matmul4x4.Proofs.AffineCertificate',
          f'def familyValues ({vargs} : Int) : List Int := [{", ".join(variables)}]']
for row,(name,expr) in row_names.items():
    shared += [f'def {name} : Row := {lean_row(row)}',
               f'theorem {name}_valid {{{vargs} : Int}} (h : 0 ≤ {expr}) :',
               f'    0 ≤ eval (familyValues {vargs}) {name} := by',
               f'  simp only [eval, dot, familyValues, {name}, List.headD, List.tail]',
               '  omega']
shared.append('end Matmul4x4.Proofs.FamilyAffineRows')
for name,content in outputs.items():
    (out/name).write_text(content)
(out/'FamilyAffineRows.lean').write_text('\n'.join(shared)+'\n')
for name in ['Cap448FamilyCounts', 'Cap448FamilyTypes', 'Cap448Profiles', 'Cap448ProfileTable',
             'MajorLeafCellCheck', 'MajorLeafTables']:
    shutil.copyfile(source/(name+'.lean'),out/(name+'.lean'))
print(dict(counts, unique=len(seen), rows=len(row_names), wall=monotonic()-t0))
