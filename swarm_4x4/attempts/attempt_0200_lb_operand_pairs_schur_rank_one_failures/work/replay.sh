#!/bin/bash
set -euo pipefail
work=$(cd "$(dirname "$0")" && pwd)
area=$(cd "$work/../../.." && pwd)
proj=$(mktemp -d)
trap 'rm -rf -- "$proj"' EXIT
mkdir -p "$proj/Matmul4x4/Proofs"
cp "$area/lean_proj/"{lakefile.toml,lake-manifest.json,lean-toolchain,Matmul4x4.lean} "$proj/"
# These proof modules depend only on the campaign's elementary combinatorics.
cp "$area/snapshots/snap_0146_adeae94f_3968f706/lean/Matmul4x4/Proofs/Pigeonhole.lean" "$proj/Matmul4x4/Proofs/"
cp "$work/../candidate/lean/Matmul4x4/Proofs/"{SchurThree,SchurRankOne,SchurSelection,SchurWord,SchurMinimizers,SchurOuter}.lean "$proj/Matmul4x4/Proofs/"
cd "$proj"
lake build +Matmul4x4.Proofs.SchurOuter
LEAN_PATH="$proj/.lake/build/lib/lean" lean "$work/Axioms.lean"
