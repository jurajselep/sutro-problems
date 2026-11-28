from pathlib import Path
p=Path('work/one_free_probe.py')
s=p.read_text()
s=s.replace("    c, _, _, _, m4, q4, _, products, _, _, r9, *_ = data['row']", "    c, _, _, _, m4, q4, _, products, _, _, r9, *_ = data['row']\n    import_budget = q4")
s=s.replace('    if product_intervals:\n        for t', '    imports = []\n    if product_intervals:\n        for t')
start=s.index('            if one_free:')
end=s.index('            spills.append(charged)', start)
s=s[:start]+'''            if one_free:
                persistent = []
                for w in {states[t][a] for a in SLOTS}:
                    if w in mandatory_linear[t]:
                        persistent.append(1)
                        continue
                    future = [x for at in range(t + 1, len(states))
                              for x in uses_at[at, w]]
                    if future:
                        held = model.new_bool_var(f'held{t}_{w}')
                        model.add(sum(future) >= 1).only_enforce_if(held)
                        model.add(sum(future) == 0).only_enforce_if(held.Not())
                        persistent.append(held)
                three = model.new_bool_var(f'three_persistent{t}')
                model.add(sum(persistent) >= 3).only_enforce_if(three)
                model.add(sum(persistent) <= 2).only_enforce_if(three.Not())
                stage_imports = model.new_int_var(0, import_budget, f'imports{t}')
                imports.append(stage_imports)
                # One cheap low-rank value can survive at the next stage
                # boundary. Each earlier birth needs its own deferred low
                # read, or an above-tier quadratic import during this stage
                # to combine with the one cheap quadratic value.
                model.add(charged + stage_imports >= sum(candidates) - 1).only_enforce_if(three)
''' + s[end:]
s=s.replace('    model.add(sum(spills) <= q4)', '    model.add(sum(spills) <= q4)\n    model.add(sum(imports) <= import_budget)')
p.write_text(s)
