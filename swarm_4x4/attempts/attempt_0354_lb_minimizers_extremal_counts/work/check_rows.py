"""Check the trace row coverage against the approved native screen."""
import json
import sys

from joined_recolor import SWARM, WORK

sys.path.insert(0, str(SWARM))
from scripts.operand_groups import strict_groups

source = next((SWARM / "attempts").glob("attempt_0219_*/work/frontier.json"))
frontier = json.loads(source.read_text())["caps"][0]
native = [tuple(map(int, line.split())) for line in (WORK / "native448.rows").read_text().splitlines()]
fields = ("frequent", "products", "distinct_min", "distinct_max")
allowed = {tuple(group[k] for k in fields) for group in frontier["groups"]
           if group["surviving_directions"]}
filtered = set()
for row in native:
    group, = strict_groups([row], frequent_surplus=True, small_product_visibility=True)
    if tuple(group[k] for k in fields) in allowed:
        filtered.add(row)
archive = next((SWARM / "attempts").glob("attempt_0323_*/work/traces448.json"))
archived = {tuple(item["row"]) for item in json.loads(archive.read_text())["paths"]}
assert archived == filtered
print(f"{len(native)} native rows, {len(filtered)} screened rows, archive covers all screened rows")
