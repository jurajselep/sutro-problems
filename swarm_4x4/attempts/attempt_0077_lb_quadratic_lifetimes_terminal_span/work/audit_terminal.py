"""Audit exact backward liveness and cut states independently of the generator."""
from pathlib import Path

from matmul import score_4x4
from matmul import matmul as mm
from terminal_rank import gf2_rank

def image_vectors(terms):
    rows = [0] * 32
    for i, j in terms:
        rows[i] ^= 1 << j
        rows[j] ^= 1 << i
    return rows

def rank(terms):
    return gf2_rank(image_vectors(terms))

def audit(ir):
    inputs, ops, outputs = mm._parse(ir)
    mem = {a: ({u}, set(), 0) for u, a in enumerate(inputs)}
    reads = []
    history = []
    states = [{}]
    future = {}
    cut_states = []
    dead = set(outputs)
    last_cheap_mul = max(i for i, (op, args) in enumerate(ops, 1)
                         if op == 'mul' and args[0] <= 4)
    for step, (op, (dst, *sources)) in enumerate(ops, 1):
        args = [mem[a] for a in sources]
        reads.extend((step, op, a, birth, rank(q)) for a, (_, q, birth) in zip(sources, args)
                     if a > 4 and q)
        if op == 'mul':
            (left, ql, _), (right, qr, _) = args
            assert not ql and not qr
            q = set()
            for i in left:
                for j in right:
                    if i != j:
                        q.symmetric_difference_update({tuple(sorted((i, j)))})
            linear = set()
        elif op == 'copy':
            linear, q, _ = args[0]
        else:
            (left, ql, _), (right, qr, _) = args
            linear, q = left ^ right, ql ^ qr
        history.append((step, op, dst, list(zip(sources, args)), q))
        mem[dst] = (linear, q, step)
        states.append(mem.copy())
        if step == last_cheap_mul - 1:
            cut_states = [(a, rank(q), birth) for a, (_, q, birth) in sorted(mem.items())
                          if a <= 4 and q]
    products, final_writes, live = [], [], set(outputs)
    overwritten = set()
    for step, op, dst, args, q in reversed(history):
        future[step] = (live.copy(), overwritten.copy())
        overwritten.add(dst)
        if dst in dead:
            dead.remove(dst)
            final_writes.append(step)
        if dst in live:
            live.remove(dst)
            if op == 'mul' and q:
                products.append(step)
            elif q:
                live.update(a for a, (_, aq, _) in args if aq)
    assert not live and not dead
    seventh = sorted(final_writes)[6]

    def cut_profile(step):
        needed, rewritten = future[step]
        quadratic = {a: states[step][a][1] for a in needed if states[step][a][1]}
        carries = {a for a in quadratic if a > 4 and (a not in outputs or a in rewritten)}
        selected = [q for a, q in quadratic.items() if a <= 4 or a in carries]
        return dict(step=step, carries=sorted(carries), joint_image=gf2_rank(
            v for q in selected for v in image_vectors(q)))

    return dict(cost=score_4x4(ir), p=len(products), e4=sum(a>4 for a in outputs), q4=len(reads),
                seventh=seventh, last_cheap_mul=last_cheap_mul,
                cuts=[cut_profile(step) for step in (seventh, last_cheap_mul - 1, last_cheap_mul)],
                at_cut=cut_states, reads=reads, products_before_terminal=sum(
                    step < last_cheap_mul for step in products))

if __name__ == '__main__':
    for name in ('terminal_3', 'terminal_4', 'terminal_early'):
        result = audit(Path(__file__).with_name(name + '.ir').read_text())
        assert result['p'] == 56
        assert (result['e4'], result['q4']) == ((13, 0) if name.endswith('3') else (12, 1))
        if name == 'terminal_early':
            ((read, _, _, birth, _),) = result['reads']
            assert birth < result['seventh'] < result['last_cheap_mul'] < read
            assert [len(c['carries']) for c in result['cuts']] == [1, 1, 1]
        print(name, result)
