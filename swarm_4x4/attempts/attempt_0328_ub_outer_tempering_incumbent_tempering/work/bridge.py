"""Explore exact-tier relay handoff moves and deduplicate vertices by arithmetic order."""
import argparse
from collections import Counter, defaultdict
import gzip
import json
from pathlib import Path
import random
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(next((ROOT / 'attempts').glob('attempt_0097*')) / 'work'))
from exact_alloc import (
    SSAOp, SSAProgram, addr_cost, canonicalize_ssa, color_tiers_fast,
    decompile_semantics, emit_ir_from_ssa, parse_ir_to_ssa, verify_and_score_ir,
    np, linprog, coo_matrix, Bounds, LinearConstraint, milp, vstack,
)

BASE = 665
CAPS = np.arange(1, 16, 2)
SCALE = 4096
OPCODE = {'copy': 0, 'mul': 1, 'add': 2}


def key(prog):
    semantic = decompile_semantics(prog)
    return tuple(semantic[op.dest][1:] for op in prog.ops if op.code != 'copy')


def signature(prog):
    return (bytes(v for op in prog.ops
                  for v in (OPCODE[op.code], *op.srcs, *([0] if op.code == 'copy' else []))),
            bytes(prog.outputs))


def liveness(prog):
    count = len(prog.ops) + 32
    assert all(op.dest == i for i, op in enumerate(prog.ops, 32))
    start = np.maximum(np.arange(count) - 31, 0)
    end = start.copy()
    reads = np.zeros(count, dtype=np.int64)
    for pos, op in enumerate(prog.ops, 1):
        for source in op.srcs:
            end[source] = pos
            reads[source] += 1
    end[list(prog.outputs)] = len(prog.ops) + 1
    reads[list(prog.outputs)] += 1
    return start, end, reads


class Prices:
    def __init__(self, prog):
        birth, end, reads = liveness(prog)
        m = len(prog.ops) + 1
        live = (birth[None, :] < np.arange(1, m + 1)[:, None]) & (
            end[None, :] >= np.arange(1, m + 1)[:, None])
        cliques, representative = np.unique(live, axis=0, return_index=True)
        lens = cliques.sum(axis=1)
        keep = np.array([not np.any((lens > l) & np.all(cliques | ~row, axis=1))
                         for row, l in zip(cliques, lens)])
        cliques = cliques[keep]
        representative = representative[keep]
        rows, cols, b, tags = [], [], [], []
        for live_row, idx in zip(cliques, representative):
            values = np.flatnonzero(live_row)
            for tier, cap in enumerate(CAPS):
                if len(values) > cap:
                    cols.extend(values * len(CAPS) + tier)
                    rows.extend([len(b)] * len(values))
                    b.append(cap)
                    tags.append((idx, tier))
        n = len(reads)
        tiers = len(CAPS)
        matrix = coo_matrix((np.ones(len(cols)), (rows, cols)), shape=(len(b), n*tiers))
        eq = coo_matrix((np.ones(n*tiers), (np.repeat(np.arange(n), tiers), np.arange(n*tiers))),
                        shape=(n, n*tiers))
        opt = linprog((reads[:, None] * np.arange(1, tiers+1)).ravel(),
                      A_eq=eq.tocsc(), b_eq=np.ones(n), A_ub=matrix.tocsc(), b_ub=b,
                      bounds=(0, None), method='highs')
        assert opt.success, opt.message
        self.prices = np.zeros((m, tiers), dtype=np.int64)
        self.prices[tuple(np.asarray(tags).T)] = np.maximum(
            0, np.rint(-SCALE * opt.ineqlin.marginals)).astype(np.int64)
        self.prefix = np.vstack((np.zeros(tiers, dtype=np.int64), self.prices.cumsum(axis=0)))
        self.credit = int(self.prices.sum(axis=0) @ CAPS)
        self.lp = opt.fun
        self.x = opt.x
        self.weights = (reads[:, None] * np.arange(1, tiers+1)).ravel()
        self.matrix = matrix.tocsc()
        self.eq = eq.tocsc()
        self.capacity = b
        self.life = birth, end, reads

    def solve_cutoff(self, cutoff):
        birth, end, reads = self.life
        if self.bound(birth, end, reads) > cutoff:
            return None, None, 'dual'
        x = self.x
        if not np.allclose(x, x.round(), rtol=0, atol=1e-7):
            matrix = vstack([self.eq, self.matrix, self.weights[None,:]], format='csc')
            opt = milp(self.weights, integrality=np.ones_like(self.weights),
                       bounds=Bounds(0, 1),
                       constraints=LinearConstraint(
                           matrix, np.r_[np.ones(len(reads)), np.zeros(len(self.capacity)+1)],
                           np.r_[np.ones(len(reads)), self.capacity, cutoff]),
                       options={'time_limit': .22})
            if opt.status == 2:
                return None, None, 'integer_infeasible'
            if opt.x is None:
                return None, None, 'unresolved'
            x = opt.x
        discrete = x.round().astype(np.int64)
        score = int(discrete @ self.weights)
        if score > cutoff or not np.all(self.eq @ discrete == 1):
            return None, None, 'unresolved'
        if np.any(self.matrix @ discrete > self.capacity):
            return None, None, 'unresolved'
        tiers = discrete.reshape(-1, len(CAPS)).argmax(axis=1) + 1
        return color_tiers_fast(len(reads), birth, end, reads, tiers), score, 'feasible'

    def bound(self, birth, end, reads):
        if end.max() >= len(self.prefix):
            return 0
        tier_cost = reads[:, None] * (SCALE * np.arange(1, len(CAPS)+1))
        total = (tier_cost + self.prefix[end] - self.prefix[birth]).min(axis=1).sum()
        return (int(total) - self.credit + SCALE - 1) // SCALE


class Parent:
    def __init__(self, ir):
        self.ir = ir
        self.prog, addresses = parse_ir_to_ssa(ir)
        self.tiers = {v: addr_cost(a) for v, a in addresses.items()}
        self.tags = decompile_semantics(self.prog)
        self.order = key(self.prog)
        self.ops = self.prog.ops
        self.copies = [i for i, op in enumerate(self.ops) if op.code == 'copy']
        self.uses = defaultdict(list)
        self.replicas = defaultdict(list)
        for val, tag in self.tags.items():
            self.replicas[tag].append(val)
        for i, op in enumerate(self.ops):
            for source in op.srcs:
                self.uses[source].append(i)
        for val in self.prog.outputs:
            self.uses[val].append(len(self.ops))

    def singles(self, all_relocations=False):
        """Single swap (any two instructions), single capture slide, single read reroute."""
        n = len(self.ops)
        for i, left in enumerate(self.ops):
            for j in range(i+1, n):
                right = self.ops[j]
                if any(p <= j for p in self.uses[left.dest]):
                    break
                if any(s >= 32+i for s in right.srcs):
                    continue
                yield ('swap', i, j), self.edit(swap=(i,j))
        moved = range(n) if all_relocations else self.copies
        for i in moved:
            op = self.ops[i]
            for j in range(max(0, max(op.srcs)-31), min(self.uses[op.dest], default=n)+1):
                if j != i and j != i+1:
                    yield ('relocate', i, j), self.edit(relocate=(i,j))
        for i, op in enumerate(self.ops):
            for s in op.srcs:
                for alt in self.replicas[self.tags[s]]:
                    if alt != s and alt < 32+i:
                        yield ('read', i, s, alt), self.edit(route=(i,s,alt))
        if all_relocations:
            for rotation in self.rotation_specs():
                yield ('trees', (rotation,)), self.edit(rotations=(rotation,))

    def compounds(self, radius, rng, exhaustive=False):
        """Shift a capture, hand off one read, and swap two arithmetic instructions."""
        n = len(self.ops)
        relay_choices = []
        for i in self.copies:
            op = self.ops[i]
            group = self.replicas[self.tags[op.dest]]
            old_reads = self.uses[op.dest]
            if not old_reads:
                continue
            begin = max(0, i-radius)
            end = min(n, i+radius+1)
            for j in range(begin, end):
                if j in (i, i+1):
                    continue
                for source in group:
                    if source == op.dest or source >= 32+j:
                        continue
                    routes = [None]
                    for val in group:
                        if val == op.dest:
                            routes.extend((q,val,source) for q in old_reads if q < n)
                        else:
                            routes.extend((q,val,op.dest) for q in self.uses[val]
                                          if j-radius <= q <= j+radius and q < n and q != i)
                    for route in routes:
                        relay_choices.append(((i,j,source), route))
        rng.shuffle(relay_choices)
        for relay, route in relay_choices:
            i, j, source = relay
            swaps = []
            low, high = max(0,min(i,j)-3), min(n,max(i,j)+4)
            for a in range(low,high):
                op = self.ops[a]
                if op.code == 'copy':
                    continue
                for b in range(a+1,min(high,a+6)):
                    other = self.ops[b]
                    if other.code == 'copy' or op.dest in other.srcs:
                        continue
                    swaps.append((a,b))
            if not exhaustive:
                rng.shuffle(swaps)
                swaps = swaps[:5]
            for swap in swaps + [None]:
                yield ('handoff', relay, route, swap), self.edit(swap, relay, route)

    def replacements(self, radius, rng):
        """Trade one capture for a stage of a different value."""
        n = len(self.ops)
        options = []
        for i in self.copies:
            old = self.ops[i]
            old_uses = self.uses[old.dest]
            if not old_uses or n in old_uses:
                continue
            for val, uses in self.uses.items():
                if self.tags[val] == self.tags[old.dest]:
                    continue
                for a in range(len(uses)-1):
                    if abs(i-uses[a]) > radius:
                        continue
                    for b in range(a+2, len(uses)+1):
                        group = uses[a:b]
                        if n in group:
                            continue
                        for dst in range(max(0, val-31, group[0]-4), group[0]+1):
                            options.append((i, dst, val, tuple(group)))
        rng.shuffle(options)
        for i, dst, source, group in options:
            old = self.ops[i]
            old_uses = self.uses[old.dest]
            alternates = [v for v in self.replicas[self.tags[old.dest]]
                          if v != old.dest and v < 32+min(old_uses)]
            if not alternates:
                continue
            alt = min(alternates, key=lambda v: (self.tiers[v], v))
            routes = [(q,old.dest,alt) for q in old_uses]
            routes.extend((q,source,old.dest) for q in group)
            lo, hi = max(0,dst-3), min(n,dst+5)
            pairs = [(a,b) for a in range(lo,hi) for b in range(a+1,hi)
                     if self.ops[a].code != 'copy' and self.ops[b].code != 'copy']
            if pairs:
                swap = rng.choice(pairs)
                yield ('replace', i, dst, source, group, alt, swap), self.edit(
                    swap=swap, relay=(i,dst,source), routes=routes)
            yield ('replace', i, dst, source, group, alt, None), self.edit(
                relay=(i,dst,source), routes=routes)

    def fanout(self, radius, rng):
        """Move a stage across a use and transfer a whole prefix or suffix to its sibling."""
        n = len(self.ops)
        plans = []
        for i in self.copies:
            capture = self.ops[i]
            old_reads = self.uses[capture.dest]
            if len(old_reads) < 2 or n in old_reads:
                continue
            for other in self.replicas[self.tags[capture.dest]]:
                if other == capture.dest:
                    continue
                for split in range(1,len(old_reads)):
                    for donated, kept in ((old_reads[:split],old_reads[split:]),
                                          (old_reads[split:],old_reads[:split])):
                        if other >= 32+min(donated):
                            continue
                        for gap in range(max(0,other-31,min(kept)-radius),min(kept)+1):
                            if gap not in (i,i+1):
                                plans.append((i,gap,other,tuple(donated)))
        rng.shuffle(plans)
        for i,gap,other,donated in plans:
            routes = [(q,self.ops[i].dest,other) for q in donated]
            first, last = min(i,gap), max(i,gap)
            swaps = [(a,a+1) for a in range(max(0,first-2),min(last+3,n-1))
                     if i not in (a,a+1) and self.ops[a].code != 'copy'
                     and self.ops[a+1].code != 'copy'
                     and self.ops[a].dest not in self.ops[a+1].srcs]
            rng.shuffle(swaps)
            for swap in swaps[:3] + [None]:
                yield ('fanout',i,gap,other,donated,swap), self.edit(
                    relay=(i,gap,other), routes=routes, swap=swap)

    def coupled(self, radius, rng):
        """Exchange two pairs at a common capture boundary, then test a replica switch."""
        n = len(self.ops)
        choices = []
        for cut in self.copies:
            left = range(max(0, cut-radius), cut)
            right = range(cut+1, min(n, cut+radius+1))
            for i in left:
                for j in right:
                    if self.ops[j].dest in self.ops[i].srcs or self.ops[i].dest in self.ops[j].srcs:
                        continue
                    if self.ops[i].code == self.ops[j].code == 'copy':
                        continue
                    choices.append((cut,i,j))
        rng.shuffle(choices)
        for cut, i, j in choices:
            # The second transposition can exchange a capture and an arithmetic instruction,
            # so a consumer may move with its producer across the boundary.
            left = range(max(0, i-2), min(cut+1, i+3))
            right = range(max(cut,j-2), min(n,j+3))
            partners = [(a,b) for a in left for b in right if a!=b and a!=i and b!=j]
            rng.shuffle(partners)
            for second in partners[:4]:
                yield ('coupled', cut, (i,j), second, None), self.edit(
                    swap=(i,j), second=second)
                for op_index in (i,j,*second):
                    op = self.ops[op_index]
                    for s in op.srcs:
                        group = self.replicas[self.tags[s]]
                        alt = [v for v in group if v!=s and v!=op.dest]
                        if not alt:
                            continue
                        route = (op_index,s,rng.choice(alt))
                        yield ('coupled', cut, (i,j), second, route), self.edit(
                            swap=(i,j), second=second, route=route)

    def split_cuts(self, radius, rng):
        """Make two independent adjacent exchanges, one beside an existing capture."""
        n = len(self.ops)
        possible = [i for i in range(n-1)
                    if self.ops[i].dest not in self.ops[i+1].srcs]
        choices = [(i,j) for i in possible for j in possible
                   if 2 <= abs(i-j) <= radius
                   and (self.ops[i].code == 'copy' or self.ops[i+1].code == 'copy')
                   and self.ops[j].code != 'copy' and self.ops[j+1].code != 'copy']
        rng.shuffle(choices)
        for i,j in choices:
            yield ('split', i, j), self.edit(swap=(i,i+1), second=(j,j+1))

    def packets(self, radius, rng):
        """Reverse two contiguous staging packets and optionally switch one operand route."""
        n = len(self.ops)
        candidates = []
        for c in self.copies:
            for a in range(max(c-radius,0), c):
                for b in range(c+1, min(c+radius+1,n+1)):
                    if b-a >= 4:
                        candidates.append((a,c,b))
        rng.shuffle(candidates)
        for a,c,b in candidates:
            packet = (a,c,b)
            yield ('packets',packet,None), self.edit(packet=packet)
            for i in range(a,b):
                op = self.ops[i]
                for s in op.srcs:
                    replica = self.replicas[self.tags[s]]
                    for other in replica:
                        if other == s or other >= 32+b:
                            continue
                        route = (i,s,other)
                        yield ('packets',packet,route), self.edit(packet=packet, route=route)

    def rotation_specs(self):
        for c, root in enumerate(self.ops):
            if root.code != 'add':
                continue
            for int_id, outer in (root.srcs, root.srcs[::-1]):
                i = int_id-32
                if i < 0 or self.ops[i].code != 'add' or self.uses[int_id] != [c]:
                    continue
                inner = self.ops[i]
                for stay, expelled in (inner.srcs, inner.srcs[::-1]):
                    for gap in sorted({max(i,outer-31),c}):
                        yield (i,c,stay,expelled,outer,gap)

    def paired_trees(self, radius, rng):
        specs = list(self.rotation_specs())
        choices = []
        for idx, first in enumerate(specs):
            for second in specs[idx+1:]:
                cuts = [first[0], first[1], second[0], second[1]]
                if len(set(cuts)) != 4 or abs(first[1]-second[1]) > radius:
                    continue
                if self.tags[self.ops[first[1]].dest][1] == self.tags[self.ops[second[1]].dest][1]:
                    continue
                choices.append((first,second))
        rng.shuffle(choices)
        for rotations in choices:
            yield ('trees',rotations), self.edit(rotations=rotations)

    def edit(self, swap=None, relay=None, route=None, routes=(), second=None, packet=None,
             rotations=(), relocate=None):
        ops = self.ops.copy()
        for i, old, new in ([route] if route else routes):
            op = ops[i]
            ops[i] = SSAOp(op.code, op.dest, tuple(new if s == old else s for s in op.srcs))
        if swap:
            i, j = swap
            ops[i], ops[j] = ops[j], ops[i]
        if second:
            i, j = second
            ops[i], ops[j] = ops[j], ops[i]
        if packet:
            a,c,b = packet
            ops[a:b] = ops[c:b] + ops[a:c]
        if rotations:
            delayed = {}
            for i,j,stay,expelled,outer,gap in rotations:
                inner, parent = ops[i], ops[j]
                ops[j] = SSAOp('add',parent.dest,(inner.dest,expelled))
                delayed[i] = (gap, SSAOp('add',inner.dest,(stay,outer)))
            placements = defaultdict(list)
            for i, (gap, instruction) in delayed.items():
                placements[gap].append(instruction)
            ops = [entry for idx, op in enumerate(ops)
                   for entry in placements[idx] + ([] if idx in delayed else [op])]
        if relay:
            i, j, source = relay
            op = ops.pop(i)
            ops.insert(j-(i<j), SSAOp('copy', op.dest, (source,)))
        if relocate:
            i, j = relocate
            ops.insert(j-(i<j), ops.pop(i))
        remap = {}
        new_ops = []
        for op in ops:
            try:
                srcs = tuple(s if s < 32 else remap[s] for s in op.srcs)
            except KeyError:
                return None
            dest = len(new_ops) + 32
            remap[op.dest] = dest
            new_ops.append(SSAOp(op.code, dest, srcs))
        return SSAProgram(new_ops, tuple(remap[v] for v in self.prog.outputs)), remap

    def color(self, child, remap, birth, end, reads):
        tiers = np.zeros(len(reads), dtype=np.int64)
        tiers[:32] = [self.tiers[i] for i in range(32)]
        for old, new in remap.items():
            tiers[new] = self.tiers[old]
        cost = int(tiers @ reads)
        if cost > BASE:
            return None, cost
        delta = np.zeros((len(child.ops)+2, len(CAPS)), dtype=np.int16)
        np.add.at(delta, (birth, tiers-1), 1)
        np.add.at(delta, (end, tiers-1), -1)
        if np.any(delta.cumsum(axis=0) > CAPS):
            return None, cost
        return color_tiers_fast(len(reads), birth, end, reads, tiers.tolist()), cost


def run(opts):
    rng = random.Random(opts.seed)
    started = time.monotonic()
    counts = Counter()
    vertices, orders, scores = [], {}, {}
    fingerprints = {}
    emitted = {}
    best = BASE
    prefix = Path(opts.prefix)
    archive = gzip.open(prefix.with_suffix('.jsonl.gz'), 'wt', compresslevel=3)
    edges = prefix.with_suffix('.edges.jsonl').open('w')

    def record(payload):
        edges.write(json.dumps(payload, separators=(',',':'))+'\n')

    def add(ir, score, parent, move, order=None):
        nonlocal best
        if ir not in emitted:
            assert verify_and_score_ir(ir) == score
            emitted[ir] = len(emitted)
            archive.write(json.dumps({'w': emitted[ir], 'score': score, 'ir': ir},
                                     separators=(',',':'))+'\n')
            counts['scored_emitted'] += 1
        if order is None:
            order = key(parse_ir_to_ssa(ir)[0])
        if order not in orders:
            orders[order] = len(vertices)
            vertices.append(ir)
            scores[orders[order]] = score
        vertex = orders[order]
        if parent is not None or move == 'seed':
            record([parent,vertex,emitted[ir],score,move,ir == vertices[vertex]])
        if score < best:
            best = score
            prefix.with_suffix('.best.ir').write_text(ir)
            print('EXIT', parent, vertex, score, move, flush=True)
        return vertex

    for file in opts.seeds:
        ir = Path(file).read_text()
        assert verify_and_score_ir(ir) == BASE
        add(ir, BASE, None, 'seed')
    seeds = len(vertices)

    def search(parent_id, candidates, cap, exhaustive):
        parent = Parent(vertices[parent_id])
        prices = Prices(parent.prog)
        since_new = len(vertices)
        local = Counter()
        for move, proposal in candidates(parent):
            if sum(local.values()) >= cap or time.monotonic()-started > opts.seconds or best < BASE:
                break
            if proposal is None:
                local['illegal'] += 1
                continue
            child, remap = proposal
            fingerprint = signature(child)
            cached = fingerprints.get(fingerprint)
            if cached is not None:
                if cached[0] is not None:
                    ir, score, order = cached
                    add(ir, score, parent_id, move, order)
                local['cached'] += 1
                continue
            birth, end, reads = liveness(child)
            if np.any(reads[32:] == 0):
                child = canonicalize_ssa(child)
                remap = None
                birth, end, reads = liveness(child)
            bound = prices.bound(birth, end, reads)
            if bound > BASE or (exhaustive and bound >= BASE):
                local['price'] += 1
                if bound > BASE:
                    fingerprints[fingerprint] = (None,)
                continue
            assign, score = None, None
            if not exhaustive and remap is not None:
                assign, score = parent.color(child, remap, birth, end, reads)
            if assign is None or bound < BASE:
                if not exhaustive and assign is None and bound > opts.screen:
                    local['screen'] += 1
                    continue
                cutoff = BASE-1 if exhaustive or assign is not None else BASE
                checked, checked_score, status = Prices(child).solve_cutoff(cutoff)
                local[status] += 1
                if checked is not None:
                    assign, score = checked, checked_score
                elif assign is None:
                    if status != 'unresolved' and cutoff == BASE:
                        fingerprints[fingerprint] = (None,)
                    continue
            assert assign is not None
            order = key(child)
            # Keep witnesses only for a new arithmetic order or a strict exit.
            # Edges to an existing vertex require exactly the stored representative.
            if order in orders and score == BASE:
                ir = emit_ir_from_ssa(child, assign)
                vid = orders[order]
                if ir == vertices[vid]:
                    add(ir, score, parent_id, move, order)
                else:
                    local['projected_duplicate'] += 1
                    if opts.projected:
                        add(ir, score, parent_id, move, order)
                fingerprints[fingerprint] = (ir,score,order) if opts.projected or ir == vertices[vid] else (None,)
            else:
                ir = emit_ir_from_ssa(child, assign)
                add(ir, score, parent_id, move, order)
                fingerprints[fingerprint] = (ir,score,order)
            local['feasible'] += 1
        counts.update(local)
        print(parent_id, 'LP', round(prices.lp,4), 'new',len(vertices)-since_new,
              'time',round(time.monotonic()-started,2), dict(local), flush=True)
        edges.flush()
        archive.flush()

    search(0, lambda p: p.singles(opts.all_relocations), opts.single_cap, True)
    for i in range(opts.parents):
        if i >= len(vertices) or best < BASE or time.monotonic()-started > opts.seconds:
            break
        if opts.mode == 'replace':
            search(i, lambda p: p.replacements(opts.radius, rng), opts.cap, False)
        elif opts.mode == 'single':
            search(i, Parent.singles, opts.cap, False)
        elif opts.mode == 'coupled':
            search(i, lambda p: p.coupled(opts.radius, rng), opts.cap, False)
        elif opts.mode == 'split':
            search(i, lambda p: p.split_cuts(opts.radius, rng), opts.cap, False)
        elif opts.mode == 'packets':
            search(i, lambda p: p.packets(opts.radius, rng), opts.cap, False)
        elif opts.mode == 'trees':
            search(i, lambda p: p.paired_trees(opts.radius, rng), opts.cap, False)
        elif opts.mode == 'fanout':
            search(i, lambda p: p.fanout(opts.radius, rng), opts.cap, False)
        else:
            search(i, lambda p: p.compounds(opts.radius, rng, opts.exhaustive_compounds), opts.cap, False)
    print('SUMMARY', 'seeds',seeds,'vertices',len(vertices),'best',best,dict(counts),flush=True)
    archive.close()
    edges.close()


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('prefix')
    parser.add_argument('seeds', nargs='+')
    parser.add_argument('--seed', type=int, default=328)
    parser.add_argument('--seconds', type=float, default=120)
    parser.add_argument('--single-cap', type=int, default=20000)
    parser.add_argument('--cap', type=int, default=400)
    parser.add_argument('--parents', type=int, default=64)
    parser.add_argument('--radius', type=int, default=6)
    parser.add_argument('--screen', type=int, default=665)
    parser.add_argument('--exhaustive-compounds', action='store_true')
    parser.add_argument('--projected', action='store_true')
    parser.add_argument('--all-relocations', action='store_true')
    parser.add_argument('--mode', choices=['handoff','replace','single','coupled','split','packets','trees','fanout'],
                        default='handoff')
    run(parser.parse_args())
