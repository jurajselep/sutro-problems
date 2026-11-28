"""Reconstruct the selected physical rows and replay their stored refutation using Lean."""
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter
import hashlib
import json
import lzma
import subprocess

from families import cats, prior, rows, box, w
from adder import Adder

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    start = perf_counter()
    selected = json.loads((prior / 'reduced-rows.json').read_text())
    assert len(selected) == len(set(selected)) == 163
    assert set(selected).isdisjoint((*cats['selector_ranks'], *cats['tag_checksums'], *cats['edge_total']))
    encoder = Adder(box)
    for index in selected:
        encoder.row(*rows[index])
    meta = json.loads((prior / 'certificates.json').read_text())['reduced']
    proof = lzma.decompress((w / 'reduced.lrat.xz').read_bytes())
    assert digest(proof) == meta['cert_sha256']
    with TemporaryDirectory() as tmp:
        dest = Path(tmp)
        cnf = dest / 'formula.cnf'
        with cnf.open('w') as out:
            print('p cnf', encoder.top, len(encoder.clauses), file=out)
            for clause in encoder.clauses:
                print(*clause, 0, file=out)
        assert digest(cnf.read_bytes()) == meta['cnf_sha256']
        cert = dest / 'proof.lrat'
        cert.write_bytes(proof)
        lean = Path.home() / '.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean'
        out = subprocess.check_output([lean, '--run', prior / 'Replay.lean', cnf, cert, dest / 'retrim.lrat'], text=True)
        assert 'check=true' in out
        print(json.dumps({'rows': len(selected), 'bytes_xz': (w / 'reduced.lrat.xz').stat().st_size, 'wall_seconds': perf_counter()-start, 'replay': out.strip()}))

if __name__ == '__main__':
    main()
