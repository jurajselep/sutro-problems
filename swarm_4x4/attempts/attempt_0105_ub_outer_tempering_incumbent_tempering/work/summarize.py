from collections import Counter
from pathlib import Path
import re

for f in sorted(Path('work').glob('*.log')):
    text = f.read_text()
    if not text.startswith('window '):
        continue
    wins = re.findall(r'^window (\S+).*?^status: (\w+).*?^best_bound: (\S+)',text,re.M|re.S)
    witnesses = re.findall(r'^canonical score (\d+)',text,re.M)
    if f.name.startswith('sweep'):
        print(f.name, dict(Counter(status for _,status,_ in wins)),
              'unresolved', [window for window,status,_ in wins if status=='UNKNOWN'])
    else:
        print(f.name, wins or 'running', 'canonically scored', witnesses)
