from collections import Counter
from ortools.sat.python import cp_model

def solve(cap, spill, carry_cut, suffix_cut):
    model = cp_model.CpModel()
    names = 'c n0 n1 n4 m4 q4 t0 p q1 e4 r9 r16 r25 suffix carry'.split()
    variables = [model.new_int_var(0, cap, name) for name in names]
    c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,suffix,carry = variables
    arrivals = 3*n4+m4
    total = t0+n1+p+q1+n4+m4+q4+e4+r9+r16+r25+31
    def add(*clauses):
        for clause in clauses:
            model.add(clause)
    def either(left, right):
        branch = model.new_bool_var('')
        model.add(left).only_enforce_if(branch)
        model.add(right).only_enforce_if(~branch)
    add(32<=c+n0,31<=c+n1,28<=c+n4,n0+2*p+64<=t0,n0+3*p+32<=t0,
        536+5*c<=2*t0+2*m4+4*p,p+32<=2*q1,
        528+5*c<=4*(n1+m4+q1)+6*p,
        93<=arrivals+3*q4,12<=e4,13<=e4+q4,196<=t0+m4,34<=r9,
        656+3*c<=2*t0+2*n0+4*m4+4*p,756<=2*t0+2*n0+4*r9+c+4*p,
        20<=r16,(8 if spill else 7)<=r25,total<=cap)
    either(538+5*c<=2*t0+2*m4+4*p,408+5*c<=2*n0+2*m4+8*p)
    either(588+3*c<=2*t0+2*r9+4*p,522+3*c<=2*t0+2*r9+2*p)
    either(q4>=3,96<=arrivals+2*q4)
    add(carry<=suffix,suffix<=q4)
    if carry_cut:
        either(carry>=2,96<=arrivals+carry)
        either(carry>=3,96<=arrivals+2*carry)
    if suffix_cut:
        extra = model.new_int_var(0,cap,'suffix_minus_one')
        model.add_max_equality(extra, [0,suffix-1])
        either(q4>=3,96<=arrivals+suffix+2*extra)
    if not (carry_cut or suffix_cut):
        add(suffix==0,carry==0)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 70
    class Rows(cp_model.CpSolverSolutionCallback):
        def __init__(self):
            super().__init__()
            self.rows = set()
            self.witnesses = set()
        def on_solution_callback(self):
            row = tuple(self.value(var) for var in variables)
            self.rows.add(row[:-2])
            self.witnesses.add(row)
    rows = Rows()
    solver.parameters.enumerate_all_solutions = True
    status = solver.solve(model,rows)
    assert status in (cp_model.OPTIMAL, cp_model.INFEASIBLE), solver.status_name(status)
    print(cap, spill, carry_cut, suffix_cut, solver.status_name(status),len(rows.rows),
          sorted(Counter(row[5] for row in rows.rows).items()))
    if rows.rows:
        print(dict(zip(names,min(rows.witnesses))))
    return rows

if __name__ == '__main__':
    below = solve(435, False, False, False)
    frozen = solve(436, False, False, False)
    carry_only = solve(436, False, True, False)
    suffix_only = solve(436, False, False, True)
    combined = solve(436, False, True, True)
    spill_only = solve(436, True, False, False)
    all_cuts = solve(436, True, True, True)
    next_cap = solve(437, True, True, True)
    assert not below.rows
    assert len(frozen.rows) == 43
    assert carry_only.rows == suffix_only.rows == combined.rows
    assert len(combined.rows) == 35
    assert not spill_only.rows and not all_cuts.rows
    assert next_cap.rows == {row[:-1] + (8,) for row in combined.rows}
