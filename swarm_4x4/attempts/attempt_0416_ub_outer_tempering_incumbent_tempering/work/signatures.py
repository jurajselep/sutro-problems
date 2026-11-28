from collections import defaultdict
from exact_alloc import decompile_semantics

def signatures(program):
    tags = decompile_semantics(program)
    children = defaultdict(list)
    arithmetic = []
    word = []
    for op in program.ops:
        if op.code == "copy":
            children[op.srcs[0]].append(("copy",op.dest))
        else:
            word.append(op.code)
            arithmetic.append((op.code,tags[op.dest]))
        if op.code == "mul":
            for src in op.srcs:
                children[src].append(("mul",tags[op.dest]))

    def tree(v):
        return tuple(sorted((edge,tree(w) if edge=="copy" else w) for edge,w in children[v]))

    return tuple(word), tuple(arithmetic), tuple(tree(i) for i in range(32))
