"""Generate all MUL/ADD templates from compatible semantic seam pairs."""
from array import array
from collections import Counter, defaultdict


def progress(tags):
    mask = 0
    for tag in tags:
        if tag > 32:
            cell, inner = divmod(tag-32,16)
            mask |= inner << (4*cell)
    return mask


MUL = {}
for row in range(4):
    for col in range(4):
        for k in range(4):
            MUL[1 << (16*row+4*col+k)] = ('mul',1+4*row+k,17+4*k+col,
                                         32+16*(4*row+col)+(1 << k))


def reachable(start, end, x, y):
    _, a, b, z = x
    _, c, d, w = y
    if not start[a] or not start[b]:
        return False
    new = start.copy()
    new[z] += 1
    new[w] += 1
    extra = Counter((a,b,c,d))
    # A read by the second instruction of a first-instruction result
    # must use that result if no equal value was already resident.
    if (not start[c] and c != z) or (not start[d] and d != z):
        return False
    return all(0 <= new[t]-end[t] <= extra[t] for t in new.keys() | end.keys())


def all_templates(semantic_keys):
    groups = defaultdict(list)
    for raw in semantic_keys:
        codes = array('H')
        codes.frombytes(raw)
        tags = Counter(q >> 3 for q in codes)
        groups[progress(tags)].append((raw,tags))
    table = defaultdict(set)
    pairs = 0
    for prefix, begins in groups.items():
        for bit, mul in MUL.items():
            if (prefix & bit) or (prefix | bit) not in groups:
                continue
            for end,e in groups[prefix | bit]:
                for start,s in begins:
                    pairs += 1
                    increased = e - s
                    # Both outputs are new unless the product feeds the addition.
                    if not 1 <= increased.total() <= 2:
                        continue
                    for w in increased:
                        if w <= 32 or w == mul[3]:
                            continue
                        mask = w & 15
                        for a in range(1,mask):
                            if (a & mask) != a:
                                continue
                            b = mask ^ a
                            if b <= a:
                                continue
                            add = ('add',(w&~15)|a,(w&~15)|b,w)
                            for x,y in ((mul,add),(add,mul)):
                                if reachable(s,e,x,y):
                                    table[start].add((end,x,y))
    return table, pairs
