from fractions import Fraction
from math import lcm

symbols = [c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,d,k]
lean_names = 'c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d k'.split()
real_symbols = [Real(str(x)) for x in symbols]

def parse(expr):
    a,b = expr.children()
    op = expr.decl().kind()
    if op in (Z3_OP_GE,Z3_OP_GT):
        a,b=b,a
    expr = simplify(a-b+(1 if op in (Z3_OP_LT,Z3_OP_GT) else 0),som=True)
    const = substitute(expr,*[(x,IntVal(0)) for x in symbols])
    coeff = [simplify(substitute(expr,*[(x,IntVal(int(x.eq(y)))) for x in symbols])-const).as_long() for y in symbols]
    return tuple(coeff+[simplify(const).as_long()])

def render(terms):
    return ' + '.join(str(v) if not name else name if v==1 else f'{v}*{name}'
                      for name,v in terms if v) or '0'

def comparison(row):
    terms = list(zip(lean_names+[''],row))
    return f'{render([(n,v) for n,v in terms if v>0])} ≤ {render([(n,-v) for n,v in terms if v<0])}'

def farkas(facts, indent, depth=0):
    if depth > 24:
        raise RuntimeError('Branch depth exceeded')
    names, rows = [],[]
    for label, expr in facts.items():
        row = parse(expr)
        names.append(label)
        rows.append(row)
        if expr.decl().kind() == Z3_OP_EQ:
            names.append(label)
            rows.append(tuple(-v for v in row))
    for i,x in enumerate(symbols):
        names.append(None)
        rows.append(tuple(-int(i==j) for j in range(len(symbols)+1)))
    s = SolverFor('QF_LRA')
    s.add(*[Sum([v*x for v,x in zip(row,real_symbols) if v])+row[-1]<=0 for row in rows])
    if s.check()==sat:
        model=s.model()
        options=[]
        for i,x in enumerate(real_symbols):
            val=model.eval(x,model_completion=True)
            q=Fraction(val.numerator_as_long(),val.denominator_as_long()) if is_rational_value(val) else Fraction(val.as_long())
            if q.denominator > 1:
                lo=q.numerator//q.denominator
                options.append((abs(q-lo-Fraction(1,2)),i,lo))
        if not options:
            raise RuntimeError(model)
        _,i,lo = min(options)
        x=symbols[i]
        label=f'split{depth}'
        chunks=[f'{indent}by_cases {label} : {lean_names[i]} ≤ {lo}']
        for condition in (x<=lo,x>=lo+1):
            branch=farkas(facts|{label:condition},indent+'  ',depth+1)
            chunks += [indent+'· '+branch[0].lstrip(),*branch[1:]]
        return chunks
    multipliers=[Real(f'w{i}') for i in range(len(rows))]
    solver=SolverFor('QF_LRA')
    solver.add(*(t>=0 for t in multipliers))
    solver.add(*(Sum([r[j]*t for r,t in zip(rows,multipliers) if r[j]])==0 for j in range(len(symbols))))
    solver.add(Sum([r[-1]*t for r,t in zip(rows,multipliers) if r[-1]])==1)
    assert solver.check()==sat
    model=solver.model()
    weights=[]
    for t in multipliers:
        a=model.eval(t)
        weights.append(Fraction(a.numerator_as_long(),a.denominator_as_long()) if is_rational_value(a) else Fraction(a.as_long()))
    scale=lcm(*(w.denominator for w in weights))
    parts=[]
    output=[]
    for i,(name,row,weight) in enumerate(zip(names,rows,weights)):
        if not weight or name is None:
            continue
        output.append(f'{indent}have w{i} : {comparison(row)} := by omega')
        parts.append(f'w{i}' if weight*scale==1 else f'(Nat.mul_le_mul_left {int(weight*scale)} w{i})')
    assert parts
    combined=parts[0]
    for part in parts[1:]:
        combined=f'(Nat.add_le_add {combined} {part})'
    output.extend([f'{indent}have impossible := {combined}', f'{indent}clear * - impossible', f'{indent}omega'])
    return output
