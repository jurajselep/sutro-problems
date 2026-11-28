from pathlib import Path
p=Path('work/joint.py')
s=p.read_text()
start=s.index('    for i in range(left,right):\n        opcode, operands = ops[i]\n',s.index('    read_costs = {}'))
end=s.index('    outside =',start)
s=s[:start]+'''    instruction_cost = {}
    for i in range(left,right):
        opcode, operands = ops[i]
        if (i,0) in tree_flags:
            operands = tuple(sorted(operands))
        if i in handoffs:
            operands = (first+args.handoff,)
        instruction_cost[i] = sum(read_costs[i,j] if (i,j) in read_costs else value_tier[v]
                                  for j,v in enumerate(operands))
        if opcode in ('mul','add','sub'):
            model.add(instruction_cost[i] >= 3)
    if args.phase_savings:
        side,split = args.phase_savings.split(',')
        split = int(split)
        indexes = range(left,split) if side == 'early' else range(split,right)
        model.add(sum(instruction_cost[i] for i in indexes)
                  <= sum(base_cost[i] for i in indexes)-1)
        model.add(sum(instruction_cost.values()) == sum(costs))
'''+s[end:]
s=s.replace("    p.add_argument('--pivot',type=int)","    p.add_argument('--pivot',type=int)\n    p.add_argument('--phase-savings')")
p.write_text(s)
