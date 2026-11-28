"""Check the new rank against the saved cap-448 aggregate witnesses."""
import json
from pathlib import Path

source = next(Path(__file__).resolve().parents[2].glob("attempt_0540_*/work/cut_probe.json"))
for row in json.loads(source.read_text())["free"]:
    witness = row["witness"]
    groups = {i % 4 if i < 16 else 4 + (i-16)//4 for i in witness["unopened"]}
    rank = 4 * len(groups)
    slots = witness["cut_counters"]["p"] - witness["prefix_products"]
    print(row["profile"], "rank", rank, "suffix slots", slots,
          "slack even at D=0", slots-rank)
    assert slots >= rank
