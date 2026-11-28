from pathlib import Path
p=Path('work/joint.py')
s=p.read_text()
s=s.replace("    model.minimize(objective)","""    if args.diversify:
        changes = []
        for i,p in pos.items():
            moved = model.new_bool_var(f'moved{i}')
            model.add(p != i-left).only_enforce_if(moved)
            model.add(p == i-left).only_enforce_if(~moved)
            changes.append(moved)
        changed_tiers = [b for (v,g),b in chosen.items()
                         if tier(groups[g][0]) != tier(addresses[v])]
        model.maximize(sum(changes)+3*sum(changed_tiers))
    else:
        model.minimize(objective)""")
s=s.replace("assert score == self.objective_value, (score,self.objective_value)","assert score == self.value(objective), (score,self.value(objective))")
s=s.replace("    p.add_argument('--drop',action='store_true')","    p.add_argument('--drop',action='store_true')\n    p.add_argument('--diversify',action='store_true')")
p.write_text(s)
