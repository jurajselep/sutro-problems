#!/bin/bash
set -eu
a=$(cd "$(dirname "$0")/.." && pwd)
LEAN_PATH="$a/work/obj" lean -o "$a/work/obj/Matmul4x4/Proofs/FiveFamilyGraph.olean" "$a/candidate/lean/Matmul4x4/Proofs/FiveFamilyGraph.lean" > "$a/work/graph.log" 2>&1
