"""Replay the existing small refutation on only the input clauses it actually uses."""
import json
import sys
from collections import Counter
import hashlib
import lzma
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter
from families import w, prior, rows, box, cats
from core import Marked, inputs

def actions(data):
    at = 0
    def read():
        nonlocal at
        value = 0
        shift = 0
        while True:
            byte = data[at]
            at += 1
            value |= (byte & 127) << shift
            if byte < 128:
                return value
            shift += 7
    def block():
        values = []
        while (v := read()):
            values.append(v)
        return values
    while at < len(data):
        tag = data[at]
        at += 1
        if tag == ord('d'):
            yield tag, 0, [], block()
        else:
            assert tag == ord('a')
            yield tag, read(), block(), block()

def main():
    mode = sys.argv[1] if len(sys.argv)>1 else 'used'
    start = perf_counter()
    cert = lzma.decompress((prior/'endpoint-36-h1738.lrat.xz').read_bytes())
    assert hashlib.sha256(cert).hexdigest() == json.loads((prior/'certificates.json').read_text())['add-raw']['cert_sha256']
    enc = Marked(box)
    row_marks = []
    for row in rows:
        enc.marks = []
        enc.row(*row)
        row_marks.append(enc.marks)
    with TemporaryDirectory() as tmp:
        dest = Path(tmp)
        src = dest/'original.lrat'
        src.write_bytes(cert)
        used = sorted(inputs(src, len(enc.clauses)))
        used_set = set(used)
        selected = [k for k,marks in enumerate(row_marks) if used_set.intersection(marks)]
        assert selected == json.loads((prior/'core-rows.json').read_text())
        assert set(selected).isdisjoint((*cats['selector_ranks'],*cats['tag_checksums'],*cats['edge_total']))
        frequency = Counter(abs(lit) for idx in used for lit in enc.clauses[idx-1])
        for _, _, lits, _ in actions(cert):
            frequency.update(x>>1 for x in lits)
        choices = {'used': sorted(frequency), 'dense': sorted(frequency), 'frequency': frequency.most_common(), 'first': list(frequency)}
        ordered = [item[0] for item in choices[mode]] if mode=='frequency' else choices[mode]
        remap = {old:(old if mode=='used' else new) for new,old in enumerate(ordered,1)}
        cnf = dest/'used.cnf'
        with cnf.open('w') as f:
            print('p cnf', max(remap.values()), len(used), file=f)
            for idx in used:
                print(*(remap[abs(lit)] if lit>0 else -remap[-lit] for lit in enc.clauses[idx-1]), 0, file=f)
        # Preserve signs and literal numbers; only input and derived clause identifiers change.
        mapping = {old:new for new,old in enumerate(used,1)}
        data = bytearray()
        def varint(value):
            while value >= 128:
                data.append(128 | (value & 127))
                value >>= 7
            data.append(value)
        def writeblock(items):
            for item in items:
                varint(item)
            data.append(0)
        for tag, encoded, lits, refs in actions(cert):
            if tag == ord('d'):
                targets = [mapping[v>>1] * 2 + (v & 1) for v in refs if v>>1 in mapping]
                if targets:
                    data.append(tag)
                    writeblock(targets)
            else:
                old = encoded >> 1
                assert old not in mapping
                mapping[old] = len(mapping)+1
                data.append(tag)
                varint(mapping[old]*2+(encoded&1))
                writeblock(remap[x>>1]*2+(x&1) for x in lits)
                writeblock(mapping[v>>1]*2+(v&1) for v in refs)
        tiny = dest/'small.lrat'
        tiny.write_bytes(data)
        lean = Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean'
        out = subprocess.check_output([lean,'--run',prior/'Replay.lean',cnf,tiny,dest/'retrim.lrat'],text=True)
        assert 'check=true' in out
        seconds = perf_counter()-start
        packed = lzma.compress(data,preset=6)
        packed_cnf = lzma.compress(cnf.read_bytes(),preset=6)
        (w/(mode+'.cnf.xz')).write_bytes(packed_cnf)
        print(json.dumps(dict(encoding=mode, cnf_xz=len(packed_cnf), package_xz=len(packed_cnf)+len(packed), rows=len(selected), clauses=len(used), total=len(enc.clauses), bytes_cnf=cnf.stat().st_size, bytes_lrat=len(data), bytes_xz=len(packed), sha256=hashlib.sha256(data).hexdigest(), derive_and_replay_seconds=seconds, replay=out.strip())),flush=True)
        (w/(mode+'.lrat.xz')).write_bytes(packed)

if __name__ == '__main__':
    main()
