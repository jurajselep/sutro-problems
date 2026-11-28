"""Regenerate the selected sparse adjoint with exact coloring."""
import json

from block import TileProbe, WORK, ea, score


def main():
    stem = "sparse-mixed-changed"
    row = json.loads((WORK / f"{stem}.json").read_text())
    probe = TileProbe(WORK / "control.ir")
    pg = probe.build(
        row["fixed"], tuple(row["ids"]), (row["line"],), row["route"],
        contracted=tuple(row["contracted"]), omit=tuple(row["omit"]),
    )
    optimum, exact, ir, peak = score(pg, 20)
    assert exact and optimum == row["cost"] and peak == row["peak"]
    saved = (WORK / f"{stem}.ir").read_text()
    assert ea.verify_and_score_ir(saved) == optimum
    saved_ssa, _ = ea.parse_ir_to_ssa(saved)
    assert pg == saved_ssa and pg != probe.base
    print("Replay exact score", optimum, "peak live", peak, "byte match", ir == saved)


if __name__ == "__main__":
    main()
