"""Canonical scoring and independent replay of physical seam edges."""
import argparse
from collections import Counter
from pathlib import Path

from score import score_4x4


def decode(ir):
    lines = ir.strip().splitlines()
    memory = {int(addr): (i,) for i, addr in enumerate(lines[0].split(','))}
    tags = []
    order = []
    for line in lines[1:-1]:
        kind, args = line.split()
        dst, *sources = map(int, args.split(','))
        operands = tuple(sorted(memory[s] for s in sources))
        tags.append((kind, operands))
        if kind == 'mul':
            tag = (tuple(sorted(operand[0] for operand in operands)),)
        elif kind == 'add':
            tag = tuple(sorted(operands[0] + operands[1]))
        elif kind == 'copy':
            tag = operands[0]
        else:
            raise ValueError(line)
        memory[dst] = tag
        if kind != 'copy':
            order.append(tag)
    return lines, tags, tuple(order)


def records(path):
    with path.open() as source:
        for header in source:
            lines = []
            for line in source:
                if line == 'END\n':
                    break
                lines.append(line)
            else:
                raise ValueError(f'incomplete record at {header}')
            yield header.split(), ''.join(lines)


def compatible(parent, child, left, width, varying_copies=False, tail=False, rotation=False):
    a, at, _ = parent
    b, bt, _ = child
    right = left + width
    if varying_copies:
        child_right = right + len(b) - len(a)
        keep = (lambda x: x[0] == 'mul') if rotation else (lambda x: x[0] != 'copy')
        ac = [x for x in at[left:right] if keep(x)]
        bc = [x for x in bt[left:child_right] if keep(x)]
        if tail and right == len(at):
            return a[:left+1] == b[:left+1] and Counter(ac) == Counter(bc)
        return (a[:left+1] == b[:left+1] and a[right+1:] == b[child_right+1:]
                and at[right:] == bt[child_right:] and Counter(ac) == Counter(bc))
    return (a[:left+1] == b[:left+1] and a[right+1:] == b[right+1:]
            and Counter(at[left:right]) == Counter(bt[left:right]))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('prefix', type=Path)
    parser.add_argument('--allow-duplicate-layout-edges', action='store_true')
    parser.add_argument('--varying-copies', action='store_true')
    parser.add_argument('--tail', action='store_true')
    parser.add_argument('--rotation', action='store_true')
    args = parser.parse_args()
    variants = (args.varying_copies, args.tail, args.rotation)
    vertices = {}
    orders = set()
    exits = 0
    for hdr, ir in records(args.prefix.with_suffix('.irs')):
        vertex = decode(ir)
        if hdr[0] == 'EXIT':
            _, parent, score, left, width = hdr
            assert score_4x4(ir) == int(score) < 665
            assert compatible(vertices[int(parent)], vertex, int(left), int(width), *variants)
            exits += 1
            continue
        i, score, parent, depth, left, width = map(int, hdr)
        assert score_4x4(ir) == score == 665
        assert vertex[2] not in orders
        orders.add(vertex[2])
        if i:
            assert compatible(vertices[parent], vertex, left, width, *variants), hdr
        vertices[i] = vertex
    valid_edges = rejected_edges = 0
    for line in args.prefix.with_suffix('.edges').read_text().splitlines():
        parent, child, left, width = map(int, line.split())
        if compatible(vertices[parent], vertices[child], left, width, *variants):
            valid_edges += 1
        else:
            assert args.allow_duplicate_layout_edges, line
            rejected_edges += 1
    print(f'scored={len(vertices)+exits} unique_ties={len(orders)} exits={exits} '
          f'valid_edges={valid_edges} excluded_alternate_layout_edges={rejected_edges}')


if __name__ == '__main__':
    main()
