"""A scoped integer separation on a single synthetic slot assignment."""
from functools import reduce
from operator import xor

from joint_pencils import INPUTS, bits, pencil, rank, target

pencil_masks = (18, 260, 576)
first_half = sum(1 << idx for idx in range(32)
                 if (idx % 4 if idx < 16 else (idx - 16) // 4) < 2)


def character(mask):
    return reduce(xor, (pencil_masks[i] for i in bits(mask)), 0)


def active(tags, selector):
    return sum((tag & selector).bit_count() % 2 for tag in tags)


def check(slots, coords):
    tags = [tag for a, b, tag in slots if coords >> a & 1 and coords >> b & 1]
    scalars = [(active(tags, mask), rank(target(character(mask), coords)) // 2)
               for mask in range(1, 8)]
    block_rank = rank(pencil(*(target(mask, coords) for mask in pencil_masks)))
    return scalars, len(tags), (block_rank + 3) // 4


kept_tags = list(range(1, 8))
other_tags = kept_tags + [1, 2]
# The exact same slot indices, endpoints, and tags are used for both tests.
slots = [(0, 16, tag) for tag in kept_tags] + [(2, 24, tag) for tag in other_tags]
full, selected, required = check(slots, INPUTS)
assert all(available >= floor for available, floor in full)
assert selected == required == 16
half, selected_half, required_half = check(slots, first_half)
assert all(available == floor == 4 for available, floor in half)
assert (selected_half, required_half) == (7, 8)
print("full pencil slots/floor:", selected, required, "scalar slots/floors:", full)
print("projected pencil slots/floor:", selected_half, required_half, "scalar slots/floors:", half)
