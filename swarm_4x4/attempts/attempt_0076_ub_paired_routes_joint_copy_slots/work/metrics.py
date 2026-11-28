from pathlib import Path
import re
W=Path(__file__).resolve().parent
groups=['focus2_alloc','focus3_alloc','focus4_alloc','compound_alloc','wide_alloc','inserts_alloc','slides','mosaic','escape_alloc']
for group in groups:
    path=W/(group+'.log')
    if not path.exists():
        continue
    rows=[line.split() for line in path.read_text().splitlines() if line.startswith('allocation ')]
    feasible=[int(row[-3]) for row in rows if row[-1]=='True']
    opt=sum(row[-2:] == ['True','True'] for row in rows)
    print(group,len(rows),len(feasible),opt,min(feasible,default=None))
for group in ('history_run','history_fast','history_near','history_ties'):
    path=W/(group+'.log')
    lines=path.read_text().splitlines() if path.exists() else []
    rows=[line.split() for line in lines if line.startswith('master ')]
    print(group,len(rows),min((float(row[5]) for row in rows),default=None))
