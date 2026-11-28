"""Rebuild the hard-case CNF, authenticate the saved certificate and replay with Lean's standard checker."""
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter
import hashlib,json,lzma,subprocess
import adder
work=Path(__file__).resolve().parent
meta=json.loads((work/'certificates.json').read_text())['add-raw'];start=perf_counter()
with TemporaryDirectory() as temp:
    dest=Path(temp);adder.w=dest;adder.main('raw')
    cnf=dest/'add-raw.cnf';cert=dest/'proof.lrat'
    data=lzma.decompress((work/'endpoint-36-h1738.lrat.xz').read_bytes())
    assert hashlib.sha256(cnf.read_bytes()).hexdigest()==meta['cnf_sha256'] and hashlib.sha256(data).hexdigest()==meta['cert_sha256']
    cert.write_bytes(data)
    lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean'
    out=subprocess.check_output([lean,'--run',work/'Replay.lean',cnf,cert,dest/'trimmed-again.lrat'],text=True)
    assert 'check=true' in out
    print(json.dumps(dict(wall_seconds=perf_counter()-start,replay=out.strip())),flush=True)
