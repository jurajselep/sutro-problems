"""Reverse-demand replay with exact integer adjoints for each read port."""
from collections import Counter
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parents[2]))
from matmul import score_4x4

ONE = {(): 1}

def add(a, b, scale=1):
    out = Counter(a)
    for monomial, coefficient in b.items():
        out[monomial] += scale * coefficient
    return {monomial: coefficient for monomial, coefficient in out.items() if coefficient}

def mul(a, b):
    out = Counter()
    for m, c in a.items():
        for n, d in b.items():
            out[tuple(sorted(m+n))] += c*d
    return {monomial: coefficient for monomial, coefficient in out.items() if coefficient}

def derivative(poly, variable):
    out = {}
    for monomial, coefficient in poly.items():
        if variable in monomial:
            at = monomial.index(variable)
            out[monomial[:at]+monomial[at+1:]] = coefficient * monomial.count(variable)
    return out

def addr(line):
    return [int(v) for v in line.split()[-1].split(",")]

def replay(lines, variable):
    memory = {a: i for i, a in enumerate(addr(lines[0]))}
    values = [{(i,): 1} for i in range(32)]
    operations = []
    for step, line in enumerate(lines[1:-1], 1):
        op = line.split()[0]
        dst, *ports = addr(line)
        versions = [memory[a] for a in ports]
        operands = [values[v] for v in versions]
        value = (operands[0] if op == "copy" else mul(*operands) if op == "mul"
                 else add(*operands, scale=1 if op == "add" else -1))
        slopes = operands[::-1] if op == "mul" else [ONE, {(): -1 if op == "sub" else 1}]
        dest_version = len(values)
        operations.append((step, ports, versions, slopes, dest_version))
        memory[dst] = dest_version
        values.append(value)
    exits = addr(lines[-1])
    relevant, exact = set(), set()
    for a in exits:
        end = len(lines)-1
        version = memory[a]
        synthetic = (end, [a], [version], [ONE], len(values))
        demand = {len(values): ONE}
        for step, ports, versions, slopes, destination in reversed([*operations, synthetic]):
            if destination not in demand:
                continue
            for port, (address, source, slope) in enumerate(zip(ports, versions, slopes)):
                edge = mul(demand[destination], slope)
                if mul(edge, derivative(values[source], variable)):
                    relevant.add((step, port, address))
                if edge and values[source] == {(variable,): 1}:
                    exact.add((step, port, address))
                demand[source] = add(demand.get(source, {}), edge)
    return relevant, exact

def main():
    sparse, = ROOT.parent.glob("attempt_0112_*/work/best_r25.ir")
    lines = sparse.read_text().splitlines()
    initial = addr(lines[0])
    hits = []
    for variable, cheap in enumerate(initial):
        if cheap > 25:
            continue
        for key in initial:
            if key == cheap or key > 25:
                continue
            trial = [lines[0], f"add {cheap},{cheap},{key}", f"sub {cheap},{cheap},{key}", *lines[1:]]
            relevant, exact = replay(trial, variable)
            if exact and not any(step > 1 and address > 25 for step, _, address in relevant):
                hits.append((cheap, key, max(exact), trial))
                break
    assert hits
    for cheap, key, last, trial in hits:
        ir = "\n".join(trial)+"\n"
        print("overwrite", cheap, "key", key, "last exact", last,
              "score", score_4x4(ir))
    (ROOT/"work/linear_sparse.ir").write_text("\n".join(hits[0][-1])+"\n")

def live_before(lines):
    live = set(addr(lines[-1]))
    before = {}
    for step in reversed(range(1, len(lines)-1)):
        dst, *ports = addr(lines[step])
        live = (live - {dst}) | set(ports)
        before[step] = live
    return before


def distributed_controls(lines, permanent):
    initial = addr(lines[0])
    live = live_before(lines)
    for var, cheap in enumerate(initial):
        if cheap > 25:
            continue
        for key in initial:
            if key > 25 or key == cheap:
                continue
            trial = [lines[0], f"add {cheap},{cheap},{key}"]
            encoded = True
            original_uses = 0
            eligible = True
            for step, line in enumerate(lines[1:-1], 1):
                dst, *ports = addr(line)
                if encoded and cheap in ports:
                    if line == f"copy {cheap},{cheap}":
                        continue
                    if not line.startswith("mul ") or ports.count(cheap) != 1:
                        eligible = False
                        break
                    other = next(a for a in ports if a != cheap)
                    scratch = set(range(1, 26)) - live[step] - {dst, cheap, key}
                    if not scratch:
                        eligible = False
                        break
                    temp = min(scratch)
                    trial.extend([f"mul {temp},{key},{other}", line, f"sub {dst},{dst},{temp}"])
                    original_uses += 1
                    if not permanent and cheap != dst:
                        if dst == key:
                            eligible = False
                            break
                        trial.append(f"sub {cheap},{cheap},{key}")
                        encoded = False
                else:
                    trial.append(line)
                if dst == cheap:
                    encoded = False
                if (encoded and dst == key
                    and any(cheap in addr(l)[1:] for l in lines[step+1:-1])):
                    eligible = False
                    break
            if not eligible or not original_uses or (encoded and cheap in addr(lines[-1])):
                continue
            trial.append(lines[-1])
            relevant, exact = replay(trial, var)
            if any(step > 1 and address > 25 for step, _, address in relevant):
                continue
            ir = "\n".join(trial) + "\n"
            yield score_4x4(ir), cheap, key, original_uses, max(exact), max(relevant), ir


def test_distributed():
    sparse, = ROOT.parent.glob("attempt_0112_*/work/best_r25.ir")
    lines = sparse.read_text().splitlines()
    for permanent in [False, True]:
        hits = sorted(distributed_controls(lines, permanent))
        print("permanent", permanent, "hits", len(hits))
        if hits:
            print("best", hits[0][:-1])
            name = "permanent" if permanent else "delayed"
            (ROOT/"work"/f"{name}.ir").write_text(hits[0][-1])

if __name__ == "__main__":
    main()
    test_distributed()
