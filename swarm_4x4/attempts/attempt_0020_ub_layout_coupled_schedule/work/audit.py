"""Score text IR with 32-address headers in the accessible sibling repositories."""
import hashlib
import json
import subprocess
import sys
from collections import Counter
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0,str(ROOT))
import matmul

scores={}
rows=[]
for name in ('sutro-problems-optimizer','sutro_bend','sutro_rl'):
    directory=ROOT.parent/name
    if not directory.exists():
        continue
    paths=subprocess.check_output(['rg','--files','--hidden','--no-ignore','-g','*.ir',
            '-g','!.git','-g','!target',str(directory)]).decode().splitlines()
    counts=Counter()
    for filename in sorted(paths):
        p=Path(filename)
        with p.open('rb') as f:
            header = f.read(500).split(b'\n',1)[0].split(b';',1)[0]
        if header.count(b',') != 31: continue
        try:
            text = p.read_text()
            digest=hashlib.sha256(text.encode()).hexdigest()
            if digest not in scores:
                scores[digest] = matmul.score_4x4(text)
        except (UnicodeDecodeError, ValueError): continue
        counts[scores[digest]]+=1
        rows.append([name,str(p.relative_to(directory)),digest,scores[digest]])
    print(name,len(paths),dict(sorted(counts.items())),flush=True)
(HERE/'prior_art.json').write_text(json.dumps(rows,indent=1)+'\n')
print('verified files',len(rows),'distinct',len(scores),'min',min(scores.values()))
