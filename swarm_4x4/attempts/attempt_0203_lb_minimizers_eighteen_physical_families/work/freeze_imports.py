"""Copy only imported Lean source dependencies from the collaborating proof attempts."""
import re
import shutil
import sys
from pathlib import Path

attempt = Path(__file__).resolve().parent.parent
module_dir = Path('candidate/lean/Matmul4x4/Proofs')
source_dirs = [attempt / module_dir] + [next(attempt.parent.glob(f'attempt_{i:04d}_*')) / module_dir for i in (196, 190, 191, 189, 188, 187, 171)]
seen = set()
def collect(module):
    if module in seen:
        return
    seen.add(module)
    source = next((folder / f'{module}.lean' for folder in source_dirs if (folder / f'{module}.lean').exists()), None)
    if source is None:
        raise ValueError(module)
    if source.parent != source_dirs[0]:
        shutil.copy2(source, source_dirs[0] / source.name)
    for dep in re.findall(r'^import Matmul4x4\.Proofs\.([\w]+)', source.read_text(), re.M):
        collect(dep)
for top in sys.argv[1:]:
    collect(top)
print(f'{len(seen)} source modules in verified import closure')
