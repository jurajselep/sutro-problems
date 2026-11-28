#!/usr/bin/env bash
# Full source replay from the dispatch snapshot and the identified research modules.
set -euo pipefail
cd "$(dirname "$0")/.."
attempt=$PWD
project=$(mktemp -d)
trap 'rm -rf "$project"' EXIT
cp ../../lean_proj/lean-toolchain ../../lean_proj/lakefile.toml "$project/"
cp -r candidate/lean/Matmul4x4 "$project/"
mkdir -p "$project/Matmul4x4/Locked"
cp ../../lean_proj/Matmul4x4/Locked/*.lean "$project/Matmul4x4/Locked/"
cp ../attempt_0172*/candidate/lean/Matmul4x4/Proofs/{SharedImageLeaf,NullConfinement,MatrixLeafBudget}.lean "$project/Matmul4x4/Proofs/"
cp ../attempt_0168*/candidate/lean/Matmul4x4/Proofs/ConnectedLeafBudget.lean "$project/Matmul4x4/Proofs/"
cp ../attempt_0167*/candidate/lean/Matmul4x4/Proofs/InversePairingCharacter.lean "$project/Matmul4x4/Proofs/"
cp ../attempt_0170*/candidate/lean/Matmul4x4/Proofs/{TaggedAdjacency,PhysicalCharacterBudget}.lean "$project/Matmul4x4/Proofs/"
cp ../attempt_0187*/candidate/lean/Matmul4x4/Proofs/AllLeafFailures.lean "$project/Matmul4x4/Proofs/"
cp ../attempt_0188*/candidate/lean/Matmul4x4/Proofs/{LocalBranch,EndpointStarBudget,GlobalEndpointBudget,PhysicalBranchTotals,ContractedEndpointBudget}.lean "$project/Matmul4x4/Proofs/"
cp ../attempt_0189*/candidate/lean/Matmul4x4/Proofs/MajorLeaf*.lean "$project/Matmul4x4/Proofs/"
cd "$project"
lake build Matmul4x4.Proofs.PhysicalFrontierCuts
lake env lean "$attempt/work/Axioms.lean"
