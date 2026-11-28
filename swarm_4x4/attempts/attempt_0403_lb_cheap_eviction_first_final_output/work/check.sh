#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=$(realpath ../attempt_0196*/work/replay/.lake/build/lib/lean)
mkdir -p work/olean/Matmul4x4
if [[ ! -e work/olean/Matmul4x4/Proofs/SpaceTime.olean ]]; then
    cp -as "$base/Matmul4x4/." work/olean/Matmul4x4/
fi
python3 work/tag_spectrum.py | tee work/tag_spectrum.log
python3 work/route_neighborhood.py | tee work/route_neighborhood.log
bash work/lean.sh -o work/olean/Matmul4x4/Proofs/ProductTagSpectrum.olean \
    candidate/lean/Matmul4x4/Proofs/ProductTagSpectrum.lean
if [[ -L work/olean/Matmul4x4/LowerBound.olean ]]; then
    rm work/olean/Matmul4x4/LowerBound.olean
fi
bash work/lean.sh -o work/olean/Matmul4x4/LowerBound.olean \
    candidate/lean/Matmul4x4/LowerBound.lean
bash work/lean.sh work/Audit.lean | tee work/audit.log
bash work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean | tee work/gate.log
