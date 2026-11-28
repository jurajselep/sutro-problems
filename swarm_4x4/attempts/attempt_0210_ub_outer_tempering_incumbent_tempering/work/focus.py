from pathlib import Path
p=Path('work/joint.py')
s=p.read_text()
s=s.replace("    for i,b in optional.items():\n        model.add_hint", """    if args.require_extra:
        model.add(sum(optional[i] for i in range(suffix,right)) >= 1)
    for i,b in optional.items():
        model.add_hint""")
s=s.replace("    # Decompose each terminal sum",'''    permitted_roots = {roots[live_at_left[int(a)]] for a in args.route_roots.split(',') if a}
    # Decompose each terminal sum''')
s=s.replace("                alts = [v for v in candidates[roots[s]] if v != first+i","                eligible = candidates[roots[s]] if not permitted_roots or roots[s] in permitted_roots else [s]\n                alts = [v for v in eligible if v != first+i")
s=s.replace("    p.add_argument('--drop',action='store_true')","    p.add_argument('--drop',action='store_true')\n    p.add_argument('--require-extra',action='store_true')\n    p.add_argument('--route-roots',default='')")
p.write_text(s)
