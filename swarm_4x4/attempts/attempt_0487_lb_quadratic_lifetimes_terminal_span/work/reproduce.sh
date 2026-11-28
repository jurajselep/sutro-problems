#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 - <<'PY'
from pathlib import Path

lines = Path('candidate/best_4x4.ir').read_text().splitlines()
head = lines.index('mul 16,1,4')
# The first head still reads the original four, while its later users
# read the pre-head copy. Both original operand versions end at the head.
lines.insert(head, 'copy 100,4')
for i in range(head + 2, len(lines)):
    op, _, raw = lines[i].partition(' ')
    if op not in {'mul', 'add', 'sub', 'copy'}:
        continue
    dst, *src = raw.split(',')
    if dst == '4':
        break
    lines[i] = op + ' ' + ','.join([dst, *(('100' if a == '4' else a) for a in src)])
Path('work/two_evictions.ir').write_text('\n'.join(lines) + '\n')
PY
printf 'trace\tscore\thead\twidths\t(evictions,linear loss)\tsuffix linear rank\tpaths\tcarried products\ttransported kernel dim\tcut high charge\tpeak\n'
python3 work/head_eviction.py candidate/best_4x4.ir work/two_evictions.ir \
  ../attempt_0351*/work/*.ir ../attempt_0365*/work/*.ir ../attempt_0425*/work/*.ir \
  ../attempt_0303*/work/*.ir | tee work/head_eviction.tsv
python3 ../attempt_0415_lb_quadratic_lifetimes_terminal_span/work/frontier.py
bash work/check.sh gate
