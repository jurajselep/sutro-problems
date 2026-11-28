from pathlib import Path
p=Path('work/joint.py')
s=p.read_text()
s=s.replace('    costs = []\n','    costs = []\n    promotions = []\n')
s=s.replace('        value_tier[v] = sum(tier_terms)\n','''        value_tier[v] = sum(tier_terms)
        promotions += [cost_weight * (tier(pool[0])-tier(addresses[v])) * chosen[v,g]
                       for g,pool in enumerate(groups)
                       if (v,g) in chosen and tier(pool[0]) > tier(addresses[v])]
''')
s=s.replace('    for (i,j), flags in routes.items():\n        if (i,j) in tree_flags:\n            continue','    read_costs = {}\n    for (i,j), flags in routes.items():')
s=s.replace('        costs.append(read_cost)\n','''        read_costs[i,j] = read_cost
        if (i,j) not in tree_flags:
            costs.append(read_cost)
            reference = tier(addresses[ops[i][1][j]]) if i < suffix else 0
            if args.promotions is not None:
                higher = model.new_int_var(0,tier(max_addr),f'up{i}_{j}')
                model.add_max_equality(higher,[0,read_cost-reference])
                promotions.append(higher)
    if args.promotions is not None:
        model.add(sum(promotions) <= args.promotions)
    for i in range(left,right):
        opcode, operands = ops[i]
        if opcode not in ('mul','add','sub'):
            continue
        if (i,0) in tree_flags:
            operands = tuple(sorted(operands))
        model.add(sum(read_costs[i,j] if (i,j) in read_costs else value_tier[v]
                      for j,v in enumerate(operands)) >= 3)
''')
s=s.replace("    p.add_argument('--extra',default='')","    p.add_argument('--promotions',type=int)\n    p.add_argument('--extra',default='')")
p.write_text(s)
