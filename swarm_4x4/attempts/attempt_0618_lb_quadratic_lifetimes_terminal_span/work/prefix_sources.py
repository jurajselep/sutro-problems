"""Replay only genuine original inputs and physical prefix products as sources."""
from pathlib import Path
import sys

from flow import rank

def probe(path, cut):
    ins, *ops, outs = Path(path).read_text().splitlines()
    memory = {int(a): 1 << i for i,a in enumerate(ins.split(","))}
    sources = 32
    operands = []
    for t, line in enumerate(ops):
        op, args = line.split()
        dst, *src = map(int, args.split(","))
        forms = [memory[a] for a in src]
        if op == "mul":
            if t < cut:
                value = 1 << sources
                sources += 1
            else:
                operands.extend(forms)
                value = 0
        elif op == "copy":
            value = forms[0]
        else:
            value = forms[0] ^ forms[1]
        memory[dst] = value
    output = [memory[int(a)] for a in outs.split(",")]
    assert all(w & ((1 << 32) - 1) == 0 for w in output)
    return rank(output), rank(operands + output)

if __name__ == "__main__":
    for path, cut in zip(sys.argv[1::2], sys.argv[2::2]):
        print(path, cut, *probe(path, int(cut)))
