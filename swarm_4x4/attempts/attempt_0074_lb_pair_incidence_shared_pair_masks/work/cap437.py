from collections import Counter
from ortools.sat.python import cp_model

model = cp_model.CpModel()
names = 'c n0 n1 n4 m4 q4 t0 p q1 e4 r9 r16 r25 d'.split()
variables = [model.new_int_var(0, 437, name) for name in names]
c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = variables

def add(*constraints):
    for constraint in constraints:
        model.add(constraint)

def either(left, right):
    branch = model.new_bool_var('')
    model.add(left).only_enforce_if(branch)
    model.add(right).only_enforce_if(~branch)

arrival = 3*n4 + m4
cost = t0+n1+p+q1+n4+m4+q4+e4+r9+r16+r25+31
add(32<=c+n0, 31<=c+n1, 28<=c+n4, n0+2*p+64<=t0, n0+3*p+32<=t0,
    536+5*c<=2*t0+2*m4+4*p, p+32<=2*q1,
    528+5*c<=4*(n1+m4+q1)+6*p, 93<=arrival+3*q4,
    12<=e4, 13<=e4+q4, 196<=t0+m4, 34<=r9,
    656+3*c<=2*t0+2*n0+4*m4+4*p, 756<=2*t0+2*n0+4*r9+c+4*p,
    20<=r16, 8<=r25, cost<=437, 480+5*c<=4*d+8*p, 2*d+2*p+28<=t0+m4)
either(538+5*c<=2*t0+2*m4+4*p, 408+5*c<=2*n0+2*m4+8*p)
either(588+3*c<=2*t0+2*r9+4*p, 522+3*c<=2*t0+2*r9+2*p)
either(q4>=3, 96<=arrival+2*q4)

class Rows(cp_model.CpSolverSolutionCallback):
    def __init__(self):
        super().__init__()
        self.rows = set()

    def on_solution_callback(self):
        self.rows.add(tuple(self.value(v) for v in variables))

solver = cp_model.CpSolver()
solver.parameters.num_workers = 1
solver.parameters.random_seed = 74
solver.parameters.enumerate_all_solutions = True
results = Rows()
status = solver.solve(model, results)
assert status == cp_model.OPTIMAL
for floor in (0, 84, 85, 86, 1000):
    surviving = {row for row in results.rows
                 if row[-1]+2*row[7] != 120 or row[-1]+row[7] >= floor}
    print(floor, len(surviving), len({row[:-1] for row in surviving}),
          sorted(Counter((row[7], row[-1]) for row in surviving).items()))
print('witness without equality', dict(zip(names, min(row for row in results.rows
                                                      if row[-1]+2*row[7]>120))))
