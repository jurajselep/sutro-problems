from pathlib import Path
p=Path('work/joint.py')
s=p.read_text()
s=s.replace("    if args.max_extra is not None:", """    if args.require_omit:
        candidates_to_drop = [b for i,b in optional.items() if i < suffix]
        model.add(sum(candidates_to_drop) < len(candidates_to_drop))
    if args.max_extra is not None:""")
s=s.replace("                model.add_max_equality(higher,[0,read_cost-reference])","                model.add(higher >= read_cost-reference)")
s=s.replace("    else:\n        model.minimize(objective)","    elif not args.feasibility:\n        model.minimize(objective)")
s=s.replace("    p.add_argument('--drop',action='store_true')","    p.add_argument('--drop',action='store_true')\n    p.add_argument('--require-omit',action='store_true')\n    p.add_argument('--feasibility',action='store_true')")
p.write_text(s)
