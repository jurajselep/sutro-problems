#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
python3 work/make_overwrite_witness.py
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=../../.. python3 -c 'from pathlib import Path; from matmul import score_4x4; assert score_4x4(Path("work/overwrite_witness.ir").read_text()) == 1454'
lean_bin="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
mkdir -p work/oleans/Matmul4x4
cp -a ../../lean_proj/.lake/build/lib/lean/Matmul4x4/. work/oleans/Matmul4x4/
export LEAN_PATH="$PWD/work/oleans"
"$lean_bin" -o work/oleans/Matmul4x4/Proofs/ExactProducts.olean candidate/lean/Matmul4x4/Proofs/ExactProducts.lean
"$lean_bin" work/OverwriteWitness.lean
"$lean_bin" work/ReverseOverwrite.lean
"$lean_bin" work/OverwriteSaturation.lean
