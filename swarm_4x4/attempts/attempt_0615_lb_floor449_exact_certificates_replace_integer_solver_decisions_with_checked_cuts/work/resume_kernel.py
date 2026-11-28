import json
from pathlib import Path
from run_kernel import check
work=Path(__file__).resolve().parent
results=[]
for module in (work/'boxmodules.txt').read_text().splitlines():
    log=work/f'kernel-{module}.log'
    if log.exists() and 'Build completed successfully' in log.read_text() and 'sorryAx' not in log.read_text():
        results.append(dict(module=module,ok=True))
    else:
        results.append(check(module))
    (work/'kernel.json').write_text(json.dumps(results)+'\n')
