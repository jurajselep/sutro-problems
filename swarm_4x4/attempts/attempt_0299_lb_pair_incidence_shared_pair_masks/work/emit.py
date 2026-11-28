from probe import *
binary=json.loads((w/'binary.json').read_text())['cuts']
weighted=json.loads((w/'weighted.json').read_text())
pair=sorted({a|b for a in seen for b in seen})
def record(h,qs):
    def score(a):
        return sum((a&q).bit_count() for q in qs)
    w=score(65534)
    a=max(score(seen[t]) for t in compatible[h])
    g=max(map(score,seen))
    p=max(map(score,pair))
    deficit=31*w+2*score(h)-(30*a+4*g+17*p)
    if deficit>0:
        return a+64*g+4096*p+sum(q<<(18+16*i) for i,q in enumerate(qs))
    return None
blocks=[[] for _ in range(256)]
for h in sorted(masks):
    if str(h) in weighted:
        weights=weighted[str(h)]
        qs=[sum(1<<(i+1) for i,x in enumerate(weights) if x>=k) for k in range(1,5)]
        r=record(h,qs)
    else:
        r=next(x for q in binary if (x:=record(h,[q])) is not None)
    assert r is not None and r<2**82
    blocks[h%256].append((h//256)+(r<<8))
path=w.parent/'candidate/lean/Matmul4x4/Proofs/FiveMajor52Data.lean'
path.write_text('''namespace Matmul4x4.Proofs.FiveMajor52
/-- Candidate certificates grouped by the low byte of the major mask.
Each entry stores the high byte, three six-bit capacities and four
sixteen-bit threshold masks. All capacities are checked against the cut. -/
def entries : Array (List Nat) := #[
'''+',\n'.join('  ['+', '.join(map(str,b))+']' for b in blocks)+'''
]
end Matmul4x4.Proofs.FiveMajor52
''')
