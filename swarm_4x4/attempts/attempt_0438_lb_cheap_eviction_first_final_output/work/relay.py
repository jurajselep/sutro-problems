"""Permanently encode an input across copies and all four multiplications."""
import sys

from eviction import ROOT, addr, live_before, replay, score_4x4

CAP = 25

def trial_trace(lines, cheap, key, live):
    encoded = {cheap}
    trial = [lines[0], f"add {cheap},{cheap},{key}"]
    encoded_reads = []
    products = 0
    for step, line in enumerate(lines[1:-1], 1):
        dst, *ports = addr(line)
        affected = [a for a in ports if a in encoded]
        copy = line.startswith("copy ")
        if affected and not copy:
            if not line.startswith("mul ") or len(affected) != 1:
                return
            other = next(a for a in ports if a != affected[0])
            scratch = set(range(1, CAP+1)) - live[step] - {dst, key} - encoded
            if not scratch:
                return
            temp = min(scratch)
            trial.append(f"mul {temp},{key},{other}")
            encoded_reads.append(len(trial))
            trial.extend([line, f"sub {dst},{dst},{temp}"])
            products += 1
        else:
            if affected:
                encoded_reads.append(len(trial))
            trial.append(line)
        encoded.discard(dst)
        if copy and affected:
            encoded.add(dst)
        encoded &= live.get(step+1, set(addr(lines[-1])))
        if encoded and dst == key:
            return
    if encoded or products != 4:
        return
    trial.append(lines[-1])
    high_before_last = sum(
        address > CAP
        for line in trial[2:encoded_reads[-1]+1]
        for address in addr(line)[1:]
    )
    return trial, encoded_reads, high_before_last

def prune(lines):
    live = set(addr(lines[-1]))
    keep = []
    for line in reversed(lines[1:-1]):
        dst, *ports = addr(line)
        if dst not in live or line == f"copy {dst},{dst}":
            continue
        keep.append(line)
        live.remove(dst)
        live.update(ports)
    return [lines[0], *reversed(keep), lines[-1]]


def main():
    sparse, = ROOT.parent.glob("attempt_0112_*/work/best_r25.ir")
    lines = sparse.read_text().splitlines()
    clean = sys.argv[1:] == ["clean"]
    if clean:
        lines = prune(lines)
    live = live_before(lines)
    initial = addr(lines[0])
    hits = []
    for variable, cheap in enumerate(initial):
        if cheap > CAP:
            continue
        for key in initial:
            if key > CAP or key == cheap:
                continue
            result = trial_trace(lines, cheap, key, live)
            if result is None:
                continue
            trial, reads, high_before_last = result
            relevant, exact = replay(trial, variable)
            if len(exact) != 1 or any(s > 1 and a > CAP for s, _, a in relevant):
                continue
            ir = "\n".join(trial) + "\n"
            hits.append((high_before_last, score_4x4(ir), cheap, key, reads, max(relevant), ir))
    hits.sort()
    assert hits
    print(len(hits), "permanent relay encodings;", sum(row[0] == 0 for row in hits), "with no high read through last encoded use")
    print("best", hits[0][:-1])
    (ROOT/"work"/("clean_relay.ir" if clean else "relay.ir")).write_text(hits[0][-1])

if __name__ == "__main__":
    main()
