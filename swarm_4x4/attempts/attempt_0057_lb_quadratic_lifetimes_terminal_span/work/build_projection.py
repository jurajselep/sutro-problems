"""Instrument the cached Rust scan to print each projected row."""
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
source = HERE.parents[2] / "scripts/extremal_batch.rs"
original = "let rows = if cuts.saturation {"
instrumented = '''for t0 in lo..=hi {
                        eprintln!("{c} {p} {n4} {m4} {q4} {t0} {cover9}");
                    }
                    let rows = if cuts.saturation {'''
text = source.read_text()
assert text.count(original) == 1
local = HERE / "projected.rs"
local.write_text(text.replace(original, instrumented))
subprocess.run(["rustc", "--edition=2021", "-O", local, "-o", HERE / "projected"],
               check=True)
