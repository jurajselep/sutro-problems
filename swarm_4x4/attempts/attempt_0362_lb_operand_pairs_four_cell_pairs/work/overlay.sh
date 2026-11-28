#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=$(realpath ../attempt_0196_*/work/replay/.lake/build/lib/lean)
while IFS= read -r -d '' source; do
    relative=${source#"$cache"/}
    case "$relative" in
        Matmul4x4/LowerBound.olean|Matmul4x4/Proofs/HallInjection.olean|Matmul4x4/Proofs/ComponentHall.olean|Matmul4x4/Proofs/HallFrontier448.olean) continue ;;
    esac
    mkdir -p "work/olean/$(dirname "$relative")"
    if [[ ! -e "work/olean/$relative" ]]; then
        ln -s "$source" "work/olean/$relative"
    fi
done < <(find "$cache/Matmul4x4" -type f -name '*.olean' -print0)
