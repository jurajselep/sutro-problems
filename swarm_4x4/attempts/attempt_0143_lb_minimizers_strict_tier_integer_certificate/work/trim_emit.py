from pathlib import Path
p=Path('work/emit.py');s=p.read_text()
s=s.replace('set_option linter.unusedVariables false\\nnamespace','set_option linter.unusedVariables false\\nset_option maxHeartbeats 8000000\\nnamespace')
s=s.replace("for k in initial:natural+='  · omega -splitDisjunctions\\n'","""premises=[k for k in initial if not k.startswith('z')]+['overlap','finals','alt1','alt2','alt3']
def drop(*keep):
    return 'clear '+' '.join(k for k in premises if k not in keep)
for k in initial:natural+='  · '+drop(k)+'\\n    omega -splitDisjunctions\\n'""")
s=s.replace("(root/'StrictCounts.lean').write_text", """natural=natural.replace('  · by_cases hq :', '  · '+drop('overlap','finals')+'\\n    by_cases hq :')
for i in range(1,4):
    natural=natural.replace(f'  · rcases alt{i} with', '  · '+drop(f'alt{i}')+f'\\n    rcases alt{i} with')
(root/'StrictCounts.lean').write_text""")
p.write_text(s)
