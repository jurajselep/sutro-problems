"""Transfer capacity prices by semantic read/write boundaries to new orders."""
import argparse
from collections import Counter, defaultdict
import heapq
from pathlib import Path
import random

import numpy as np

from budget_master import run
from search_scipy import A, N, T, W, Model, ea, previous_dual, search


def shape(path):
    """At least one slot per gap, and an ordered second slot in the late panel."""
    program, _ = ea.parse_ir_to_ssa(path.read_text())
    extras = Counter()
    gap, copies = 0, 0
    for i in range(len(program.ops)+1):
        if i < len(program.ops) and program.ops[i].code == "copy":
            copies += 1
        else:
            target = 1 + (gap >= 63)
            extras[i] = max(0, target-copies)
            gap, copies = gap+1, 0
    return extras


class Trace:
    def __init__(self, seed):
        p, _ = ea.parse_ir_to_ssa(seed.read_text())
        tags = ea.decompile_semantics(p)
        self.keys = {r: tags[r] for r in range(32)}
        self.order, self.ops = [], {}
        for op in p.ops:
            if op.code != "copy":
                key = tags[op.dest]
                assert key not in self.ops
                self.order.append(key)
                self.ops[key] = op.code, tuple(tags[s] for s in op.srcs)
        self.out = tuple(tags[v] for v in p.outputs)
        self.successors = defaultdict(set)
        for dst, (_, sources) in self.ops.items():
            for src in sources:
                self.successors[src].add(dst)

    def legal(self, order, ops):
        seen = set(self.keys.values())
        for key in order:
            if not set(ops[key][1]) <= seen:
                return False
            seen.add(key)
        return True

    def emit(self, order, ops):
        last = {r: len(order) for r in self.out}
        for i, key in enumerate(order):
            last.update({s: i for s in ops[key][1] if s not in self.out})
        released = defaultdict(list)
        free = list(range(33, 50))
        addresses = {v: r+1 for r, v in self.keys.items()}
        for v, a in addresses.items():
            released[last[v]].append(a)
        ir = [",".join(map(str, range(1, 33)))]
        for i, v in enumerate(order):
            code, sources = ops[v]
            operands = [addresses[s] for s in sources]
            for a in released.pop(i, []):
                heapq.heappush(free, a)
            if not free:
                return
            a = heapq.heappop(free)
            addresses[v] = a
            released[last[v]].append(a)
            ir.append(f"{code} " + ",".join(map(str, [a, *operands])))
        ir.append(",".join(str(addresses[v]) for v in self.out))
        return "\n".join(ir)+"\n"

    def rotate_reduction(self, order, original, rng):
        """Replace (x+y)+z by x+(y+z) and schedule the new inner sum."""
        index = {key: i for i, key in enumerate(order)}
        candidates = []
        for outer, (code, sources) in original.items():
            if code != "add" or index[outer] < 50:
                continue
            for inner, z in (sources, sources[::-1]):
                if original[inner][0] != "add":
                    continue
                children = original[inner][1]
                for x, y in (children, children[::-1]):
                    new = ("C", y[1], y[2] | z[2])
                    if new in original:
                        continue
                    candidates.append((outer, inner, x, y, z, new))
        outer, inner, x, y, z, new = rng.choice(candidates)
        ops = original.copy()
        del ops[inner]
        ops[new] = "add", (y, z)
        ops[outer] = "add", (x, new)
        moved = [key for key in order if key != inner]
        lo = max(moved.index(y), moved.index(z))+1
        hi = moved.index(outer)
        pos = rng.choice([lo, hi, max(lo,min(hi,index[inner])),rng.randint(lo,hi)])
        moved.insert(pos,new)
        return moved, ops


def gaps(model, order):
    """Match every cut to its neighboring semantic operations."""
    result = {}
    start = j = 0
    predecessor = None
    for end, evt in enumerate(model.events + [("exit",)]):
        if evt is None:
            continue
        successor = order[j] if j < len(order) else None
        result[predecessor, successor] = list(range(start,end+1))
        j += 1
        start = end+1
        predecessor = successor
    return result


class Transport:
    def __init__(self, model, order, dual):
        self.fees = dual[:model.cuts*T].reshape(-1,T)
        self.slots = dual[model.cuts*T:]
        self.pairs = gaps(model,order)
        self.before = {n: cuts for (_,n),cuts in self.pairs.items()}
        self.after = {p: cuts for (p,_),cuts in self.pairs.items()}

    def move(self, model, order, mix):
        fees = np.zeros((model.cuts,T))
        slots = np.zeros(model.cuts)
        for (p,n), cuts in gaps(model,order).items():
            left = self.after.get(p)
            right = self.before.get(n)
            # Dual mass is split between the matched birth and read sides
            # when adjacent operations are no longer consecutive.
            if left is None or right is None:
                left = right = left or right
            if left is None:
                continue
            for weight, origin, reverse in [(1-mix,left,False),(mix,right,True)]:
                for k, old in enumerate(origin):
                    offset = len(origin)-1-k if reverse else k
                    idx = max(0,len(cuts)-1-offset) if reverse else min(k,len(cuts)-1)
                    fees[cuts[idx]] += weight * self.fees[old]
                for k, old in enumerate(origin[:-1]):
                    offset = len(origin)-2-k if reverse else k
                    if len(cuts)>1:
                        idx = max(0,len(cuts)-2-offset) if reverse else min(k,len(cuts)-2)
                        slots[cuts[idx]] += weight * self.slots[old]
        return np.r_[fees.ravel(),slots]


def slide(order, rng, focus):
    order = list(order)
    at = order.index(rng.choice(focus)) if rng.random()<.8 else rng.randrange(len(order))
    if rng.random()<.52:
        lo = max(0,min(len(order)-1,at+rng.randint(-3,3)))
        length = rng.choice([1,1,2,3,4])
        chunk = order[lo:lo+length]
        del order[lo:lo+length]
        pos = min(len(order), max(0,lo+rng.randint(-9,9)))
        order[pos:pos] = chunk
    else:
        for _ in range(rng.choice([2,2,3,4])):
            i = max(0,min(len(order)-1,at+rng.randint(-7,7)))
            j = max(0,min(len(order)-1,i+rng.randint(-7,7)))
            order.insert(j, order.pop(i))
    return order


def scout(seed, number, batch, count, variant, calibrate_depth, cutoff):
    rng = random.Random(161+batch)
    trace = Trace(seed)
    m = Model(seed,shape(seed))
    dual_file = W / f"guide_{batch}_dual.npy"
    if not dual_file.exists():
        search(seed,shape(seed),2,150,f"guide_{batch}",cutoff=665)
    dual = np.load(dual_file) if dual_file.exists() else previous_dual(m)
    guide = Transport(m,trace.order,dual)
    focus = [op for op, (code, sources) in trace.ops.items()
             if any(s in {("A",1,3),("A",2,3),("A",3,3),("B",3,0)}
                    for s in sources) or (code == "add" and op[1] in (6,10))]
    if variant == "early":
        focus = trace.order[:63]
    else:
        focus = [op for op in focus if trace.order.index(op) >= 55]
    seen = {tuple(trace.order)}
    archive = [(sum(m.price(dual,2)[0])-dual@m.cap,trace.order,trace.ops)]
    scratch = W / f"scout_{batch}.ir"
    pool = []
    rejects = Counter()
    for i in range(number):
        if i%3 and len(archive)>1:
            _, order, ops = rng.choice(archive)
        else:
            order, ops = trace.order, trace.ops
        if variant in ("slides", "early") or (variant == "mix" and rng.random()<.72):
            local = [k for k in focus if k in ops]
            moved = slide(order,rng,local)
        else:
            moved, ops = trace.rotate_reduction(order,ops,rng)
            if rng.random()<.24:
                moved = slide(moved,rng,[k for k in focus if k in ops])
        key = tuple(moved)
        if key in seen or not trace.legal(moved,ops):
            rejects["duplicate/dependency"] += 1
            continue
        seen.add(key)
        ir = trace.emit(moved,ops)
        if ir is None:
            rejects["peak"] += 1
            continue
        scratch.write_text(ir)
        other = Model(scratch,shape(scratch))
        # Screen with several complete dual assignments. In-room prices from
        # the same arithmetic positions supply a separate screening witness.
        options = [guide.move(other,moved,mix) for mix in (.15,.5,.85)]
        if m.cuts == other.cuts and np.array_equal(m.slots,other.slots):
            options.append(dual)
        merit, pick = max((float(other.price(fees,2)[0].sum()-fees@other.cap),k)
                          for k,fees in enumerate(options))
        if merit <= cutoff + 1e-7:
            pool.append((merit,i,ir,options[pick]))
            discrepancy = sum(a!=b for a,b in zip(trace.order,moved))
            if 2 <= discrepancy <= 20 and 660 <= merit <= 664.01:
                archive.append((merit,moved,ops))
                if len(archive)>65:
                    archive.pop(rng.randrange(1,len(archive)))
        else:
            rejects["price"] += 1
        if i%250 == 249:
            print("scout progress",batch,i+1,len(seen)-1,len(pool),dict(rejects),flush=True)
    print("scout complete",batch,variant,len(seen)-1,len(pool),dict(rejects),flush=True)
    # LP prices can weaken for two reasons: a real gain or a poorly mapped dual.
    # Cover all parts of the distribution with alternating high/low/mid picks.
    pool.sort(key=lambda item: (item[0],item[1]))
    drawn = []
    for center in [663.75,661.5,658.5,664.,656.,660.,662.5,653.]:
        near = sorted(pool,key=lambda item: abs(item[0]-center))
        drawn.extend(near[:max(1,count//8)])
    selected = list({item[1]:item for item in drawn}.values())
    for rank, (merit,i,ir,fees) in enumerate(selected):
        label = f"scout_{batch}_{rank:03}"
        stage = W / f"{label}_seed.ir"
        stage.write_text(ir)
        print("reprice",label,i,round(merit,6),flush=True)
        score = run(stage,shape(stage),2,cutoff,label,limit=800,dual=fees,
                    calibrate=rank < calibrate_depth)
        if score is not None and score < 665:
            (W/"improvement.ir").write_text((W/f"{label}_budget_{score}.ir").read_text())
            break


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("seed", type=Path)
    p.add_argument("batch", type=int)
    p.add_argument("variant", choices=("slides","trees","mix","early"))
    p.add_argument("--number",type=int,default=1000)
    p.add_argument("--count",type=int,default=40)
    p.add_argument("--cutoff",type=int,default=664)
    args = p.parse_args()
    scout(args.seed,args.number,args.batch,args.count,args.variant,args.count,args.cutoff)
