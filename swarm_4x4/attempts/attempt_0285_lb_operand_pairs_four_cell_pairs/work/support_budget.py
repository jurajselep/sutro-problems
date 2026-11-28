"""Upper bound on coordinate incidence for the tested linear schedules."""
import json
from random import Random

from mutate import generate
from reentry import ANCHORS, replay


def upper(data):
    assert not data["clean"]  # These rows cap every direction at three products.
    states = replay(data["ops"])
    directions = {v for mem in states for v in mem.values()}
    bonus = [max(0, (v & ((1 << 32)-1)).bit_count() - 1) for v in directions]
    # Baseline one coordinate per endpoint, plus the excess incidence of the
    # best distinct directions, each used at most three times.
    return 2 * data["row"][7] + 3 * sum(sorted(bonus, reverse=True)[:data["distinct"]])


for path in sorted(ANCHORS.glob("anchor-*.json")):
    data = json.loads(path.read_text())
    cap = upper(data)
    assert cap < 128
    print(path.stem, cap)
    if path.stem in ("anchor-168", "anchor-175"):
        bounds = [upper(draft) for draft in generate(data, Random(285), 20)]
        assert len(bounds) == 20 and max(bounds) < 128
        print(path.stem, "mutations", len(bounds), "highest upper bound", max(bounds))
