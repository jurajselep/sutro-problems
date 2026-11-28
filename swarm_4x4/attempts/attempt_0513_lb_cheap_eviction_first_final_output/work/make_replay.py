"""Emit pure-kernel checks for the fixed-address negative controls."""
import json
from pathlib import Path

here = Path(__file__).resolve().parent
source, = here.parent.parent.glob("attempt_0323_*/work/traces448.json")
records = json.loads(source.read_text())["paths"]
assert len(records) == 21
with (here / "FixedReplay.lean").open("w") as out:
    out.write("""import Matmul4x4.Proofs.FiniteEventResidency
open Matmul4x4.Spec Matmul4x4.Proofs.FiniteEventResidency
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
""")
    for index, row in enumerate(records):
        instructions = [f".{op} {d} " + " ".join(map(str, sources))
                        for op, d, sources, *_ in row["events"]]
        out.write(f"def history{index} : Program := ⟨{row['inputs']},\n")
        out.write("  [" + ",\n   ".join(instructions) + "],\n")
        out.write(f"  {row['exits']}⟩\n")
        out.write(f"""theorem fixedHistory{index} : ¬ ValidMatmul4x4 history{index} := by
  intro hv
  have bound := envelope_output history{index} hv (a := 1) (by decide)
  have cut : envelope history{index}.ops 1 < 4 := by decide
  exact (Nat.not_le_of_lt cut) bound
""")
    out.write("#print axioms fixedHistory0\n#print axioms fixedHistory20\n")
