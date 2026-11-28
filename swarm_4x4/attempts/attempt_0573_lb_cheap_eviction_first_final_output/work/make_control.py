"""Build a valid width-two separator with a first original read at the pivot."""
from pathlib import Path

lines = [",".join(map(str, range(1, 33)))]
next_temp = 33

def emit(op, left, right, dest=None):
    global next_temp
    if dest is None:
        dest = next_temp
        next_temp += 1
    lines.append(f"{op} {dest},{left},{right}")
    return dest

def a(i, k):
    return 1 + 4*i + k

def b(k, j):
    return 17 + 4*k + j

corrections = [emit("mul", a(i, 1), b(0, 0)) for i in range(4)]
first_terms = [emit("mul", a(i, 0), b(0, 0)) for i in range(3)]
emit("add", b(1, 0), b(0, 0), b(1, 0))
first_terms.append(emit("mul", a(3, 0), b(0, 0), b(0, 0)))

outputs = []
for i in range(4):
    for j in range(4):
        acc = first_terms[i] if j == 0 else emit("mul", a(i, 0), b(0, j))
        for k in range(1, 4):
            term = emit("mul", a(i, k), b(k, j))
            if (k, j) == (1, 0):
                term = emit("sub", term, corrections[i])
            acc = emit("add", acc, term)
        outputs.append(acc)
lines.append(",".join(map(str, outputs)))
Path(__file__).with_name("width_two_arrival.ir").write_text("\n".join(lines) + "\n")
