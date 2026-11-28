#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
cache=$(realpath ../attempt_0196_*/work/replay/.lake/build/lib/lean)
mkdir -p work/olean
while IFS= read -r -d '' source; do
    relative=${source#"$cache"/}
    case "$relative" in
        Matmul4x4/LowerBound.olean|Matmul4x4/Proofs/SquareCancellation.olean) continue ;;
    esac
    mkdir -p "work/olean/$(dirname "$relative")"
    if [[ ! -e "work/olean/$relative" ]]; then
        ln -s "$source" "work/olean/$relative"
    fi
done < <(find "$cache/Matmul4x4" -type f -name '*.olean' -print0)
python3 work/square_probe.py > work/square.json 2> work/square.log
python3 work/square_slack.py > work/square_slack.log
bash work/lean.sh -o work/olean/Matmul4x4/Proofs/SquareCancellation.olean \
    candidate/lean/Matmul4x4/Proofs/SquareCancellation.lean > work/lean.log
bash work/lean.sh -o work/olean/Matmul4x4/LowerBound.olean \
    candidate/lean/Matmul4x4/LowerBound.lean > work/lower.log
bash work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean | tee work/gate.log
