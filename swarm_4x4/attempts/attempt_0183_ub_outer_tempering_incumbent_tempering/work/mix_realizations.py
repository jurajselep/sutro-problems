"""Test two-junction mixed SSA copy routes on pairs of neutral realizations."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
from random import Random
from time import monotonic

from check_archive import records
from exact_alloc import SSAOp, SSAProgram, addr_cost, canonicalize_ssa, decompile_semantics, parse_ir_to_ssa
from price_boundary import price


class Trace:
    def __init__(self, ir):
        self.program, self.addresses = parse_ir_to_ssa(ir)
        self.tags = decompile_semantics(self.program)
        self.labels = {}
        counts = Counter()
        self.bounds = [0]
        self.cut_copies = defaultdict(list)
        for v in range(32):
            tag = self.tags[v]
            self.labels[v] = (tag, 0)
            counts[tag] = 1
        cut = 0
        for i, op in enumerate(self.program.ops):
            tag = self.tags[op.dest]
            self.labels[op.dest] = (tag, counts[tag])
            counts[tag] += 1
            if op.code != "copy":
                cut += 1
                self.bounds.append(i+1)
            else:
                self.cut_copies[cut].append((tag, addr_cost(self.addresses[op.dest])))
        self.bounds.append(len(self.program.ops))


def combine(a, b, left, right, policy):
    names = {}
    by_label = {}
    by_tag = defaultdict(list)
    output = []
    for v in range(32):
        tag = a.tags[v]
        by_label[a.labels[v]] = v
        by_tag[tag].append((v, addr_cost(a.addresses[v])))
        names[a,v] = names[b,v] = v

    def translate(trace, prior):
        exact = names.get((trace,prior))
        if exact is not None:
            return exact
        exact = by_label.get(trace.labels[prior])
        aliases = by_tag[trace.tags[prior]]
        if not aliases:
            return None
        if policy == 0 and exact is not None:
            return exact
        if policy == 1:
            return min(aliases, key=lambda alias: (alias[1],-alias[0]))[0]
        return aliases[-1][0]

    segments = ((a, 0, a.bounds[left]), (b, b.bounds[left], b.bounds[right]),
                (a, a.bounds[right], len(a.program.ops)))
    for trace, start, end in segments:
        for op in trace.program.ops[start:end]:
            sources = tuple(translate(trace,v) for v in op.srcs)
            if None in sources:
                return None
            v = 32+len(output)
            output.append(SSAOp(op.code,v,sources))
            names[trace,op.dest] = v
            by_label[trace.labels[op.dest]] = v
            by_tag[trace.tags[op.dest]].append((v,addr_cost(trace.addresses[op.dest])))
    exits = tuple(translate(a,v) for v in a.program.outputs)
    if None in exits:
        return None
    return canonicalize_ssa(SSAProgram(output,exits))


def run(args):
    primary = {}
    alternates = []
    for _, node, kind, ir in records(args.archive):
        if kind == "V":
            primary[node] = ir
        elif kind == "A":
            alternates.append((node,ir))
    rng = Random(183)
    rng.shuffle(alternates)
    unique = set()
    counts = Counter()
    start = monotonic()
    for node, raw in alternates:
        a, b = Trace(primary[node]), Trace(raw)
        cuts = [k for k in range(113) if a.cut_copies[k] != b.cut_copies[k]]
        if not cuts:
            continue
        for i in range(12):
            mid = rng.choice(cuts)
            left = max(0,mid-rng.randrange(1,9))
            right = min(113,mid+rng.randrange(1,12))
            first, second = (a,b) if i%2 else (b,a)
            p = combine(first,second,left,right,i%3)
            if p is None:
                continue
            sig = tuple((o.code, o.srcs) for o in p.ops), p.outputs
            if sig in unique:
                continue
            unique.add(sig)
            status, bound, witness = price(p)
            counts[status] += 1
            if witness is not None:
                Path(args.output).write_text(witness)
                print("exit", node, left, right, i%3, bound, flush=True)
                return
            if len(unique)%100 == 0:
                print("progress", node, len(unique), dict(counts), flush=True)
            if len(unique) >= args.limit or monotonic()-start >= args.seconds:
                print("final", len(unique), dict(counts), flush=True)
                return
    print("final", len(unique), dict(counts), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("archive")
    parser.add_argument("output")
    parser.add_argument("--limit", type=int, default=5000)
    parser.add_argument("--seconds", type=float, default=70)
    run(parser.parse_args())
