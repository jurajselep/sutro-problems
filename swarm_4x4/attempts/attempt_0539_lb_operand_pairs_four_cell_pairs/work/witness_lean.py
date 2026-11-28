"""Emit kernel-reducible validity checks for the two colored IR witnesses."""
from pathlib import Path

ROOT = Path(__file__).resolve().parent
with (ROOT/'Witnesses.lean').open('w') as f:
    print('import Matmul4x4.Locked.Spec\nopen Matmul4x4.Spec',file=f)
    for path, name, score in [('witness-85-85-any.ir','charged',665),
                              ('witness-84-124-zero.ir','continuous',667)]:
        inputs, *ins, outputs = (ROOT/path).read_text().splitlines()
        print(f'def {name} : Program := {{',file=f)
        print(f'  inputs := [{inputs}],\n  ops := [',file=f)
        for line in ins:
            op, args = line.split()
            print(f'    .{op} {args.replace(",", " ")},',file=f)
        print(f'  ],\n  outputs := [{outputs}]\n}}',file=f)
        print(f'''set_option maxRecDepth 200000 in
theorem {name}_score : scoreMatmul 4 {name} = some {score} := rfl

set_option maxRecDepth 200000 in
theorem {name}_cost : {name}.cost = {score} := rfl

theorem {name}_valid : ValidMatmul4x4 {name} := by
  unfold ValidMatmul4x4
  rw [{name}_score, {name}_cost]

#print axioms {name}_valid
''',file=f)
