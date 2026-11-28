"""Unpack and independently check the saved 205-row case with the pinned Lean checker."""
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter
import hashlib
import json
import lzma
import subprocess

def main():
    start = perf_counter()
    work = Path(__file__).resolve().parent
    source = next(work.parents[1].glob('attempt_0639*/work/Replay.lean'))
    meta = json.loads((work/'package.json').read_text())
    with TemporaryDirectory() as temp:
        dest = Path(temp)
        for kind in ('cnf', 'lrat'):
            data = lzma.decompress((work/f'dense.{kind}.xz').read_bytes())
            assert hashlib.sha256(data).hexdigest() == meta[kind]
            (dest/kind).write_bytes(data)
        lean = Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean'
        out = subprocess.check_output([lean,'--run',source,dest/'cnf',dest/'lrat',dest/'trim.lrat'],text=True)
        assert 'check=true' in out
        print(json.dumps({'wall_seconds':perf_counter()-start,'checker':out.strip()}))

if __name__ == '__main__':
    main()
