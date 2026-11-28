"""Cross-check the Rust enumeration against the independent CP-SAT model."""
from pathlib import Path
from benchmark_joint_reserve import reference_rows

for cap in (439, 440, 441, 442, 443):
    scan = {tuple(map(int, row.split())) for row in
            Path(__file__).with_name(f"rows{cap}").read_text().splitlines()}
    reference = reference_rows(cap, False)
    assert scan == reference, (cap, scan - reference, reference - scan)
    print(f"Cap {cap}: all {len(scan)} rows agree", flush=True)
