"""Enumerate clean cycle tag words up to an invertible relabeling of four bits."""
from collections import Counter

bits = [sum(((f & t).bit_count() % 2) << f for f in range(16)) for t in range(16)]
def census(n, words=False):
    accepted = []
    counts = Counter()
    def walk(tags, dim, seen_dark, odd, even):
        if len(tags) == n:
            if tags[-1] == tags[0]:
                return
            union = 0
            for t in tags:
                union |= bits[t]
            if union & ~seen_dark:
                return
            for f in range(1,16):
                word = [bool(bits[t] & (1 << f)) for t in tags]
                cut = word.index(False)
                run = 0
                for selected in word[cut+1:] + word[:cut+1]:
                    if selected:
                        run += 1
                    else:
                        if run and run % 2 == 0:
                            return
                        run = 0
            counts[dim] += 1
            if words:
                accepted.append((dim, tuple(tags)))
            return
        for t in range(1, (1 << dim) + (dim < 4)):
            if tags and tags[-1] == t:
                continue
            on = bits[t]
            if even & ~on:
                continue
            walk(tags+[t], dim+(t == 1 << dim), seen_dark | (65534 ^ on),
                 (seen_dark & on) & ~(odd | even) | (even & on), odd & on)
    walk([],0,0,0,0)
    return accepted if words else counts
if __name__ == '__main__':
    for n in (4,6,7,8,9,10,11,12):
        print(n, sorted(census(n).items()), flush=True)
