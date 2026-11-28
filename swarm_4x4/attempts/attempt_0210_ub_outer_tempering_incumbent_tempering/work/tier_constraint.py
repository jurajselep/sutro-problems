from pathlib import Path
p=Path('work/joint.py')
s=p.read_text()
s=s.replace("    if args.pivot is not None:\n", """    for arg in args.value_tier:
        op,min_tier,max_tier = map(int,arg.split(','))
        value = first + op
        constraint = model.add_linear_constraint(value_tier[value],min_tier,max_tier)
        if op in optional:
            model.add(optional[op] == 1)
    if args.pivot is not None:
""")
s=s.replace("    p.add_argument('--cut-owner',type=int)","    p.add_argument('--cut-owner',type=int)\n    p.add_argument('--value-tier',action='append',default=[])")
s=s.replace('        constraint = model.add_linear_constraint','        model.add_linear_constraint')
p.write_text(s)
