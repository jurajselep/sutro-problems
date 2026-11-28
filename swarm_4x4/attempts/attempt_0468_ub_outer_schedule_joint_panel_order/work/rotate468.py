"""Rotate one boundary between unequal superpanels, preserving the exterior."""
from random import Random

from hinge468 import retime
from panel468 import ops, product, scan

def trials():
    ps = list(product)
    for turn in range(1,16):
        for width_l,width_r in ((1,1),(1,2),(2,1),(1,3),(3,1),(2,2),(2,3),(3,2)):
            a,c = turn-width_l,turn+width_r
            if a < 0 or c > 16:
                continue
            left = ps[4*a:4*turn]
            right = ps[4*turn:4*c]
            lo = left[0]
            while lo > 0 and lo-1 not in product:
                lo -= 1
            hi = ps[4*c] if c < 16 else len(ops)
            # Exchange two intact superpanels, with optional row alignment
            # only at the leading and trailing columns of the new join.
            yield (a,turn,c,'intact'), retime(lo,hi,right+left,'preserve')
            for row in range(4):
                a0 = next(i for i in left[:4] if product[i][0] == row)
                b0 = next(i for i in right[-4:] if product[i][0] == row)
                first = [i for i in left[:4] if i != a0]
                last = [i for i in right[-4:] if i != b0]
                pattern = right[:-4]+last+[b0,a0]+first+left[4:]
                yield (a,turn,c,row), retime(lo,hi,pattern,'carry')

if __name__ == '__main__':
    queue = [(label,order) for label,order in trials() if order]
    Random(468).shuffle(queue)
    scan('rotate',queue)
