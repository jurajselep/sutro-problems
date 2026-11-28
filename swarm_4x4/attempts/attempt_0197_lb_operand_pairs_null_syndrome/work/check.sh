#!/usr/bin/env bash
# Clean, single-process source replay. Uses the recorded dispatch snapshot and source contributions.
set -euo pipefail
cd "$(dirname "$0")/.."
here=$PWD
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
base=../../snapshots/snap_0146_adeae94f_3968f706/lean
cp -r "$base/Matmul4x4" "$temp/"
mkdir -p "$temp/Matmul4x4/Locked"
cp ../../lean_proj/Matmul4x4/Locked/*.lean "$temp/Matmul4x4/Locked/"
dest="$temp/Matmul4x4/Proofs"
cp ../attempt_0167*/candidate/lean/Matmul4x4/Proofs/InversePairingCharacter.lean "$dest/"
cp ../attempt_0168*/candidate/lean/Matmul4x4/Proofs/ConnectedLeafBudget.lean "$dest/"
cp ../attempt_0172*/candidate/lean/Matmul4x4/Proofs/{SharedImageLeaf,NullConfinement,MatrixLeafBudget}.lean "$dest/"
cp ../attempt_0170*/candidate/lean/Matmul4x4/Proofs/{TaggedAdjacency,PhysicalCharacterBudget}.lean "$dest/"
cp ../attempt_0188*/candidate/lean/Matmul4x4/Proofs/{EndpointStarBudget,GlobalEndpointBudget,LocalBranch}.lean "$dest/"
cp candidate/lean/Matmul4x4/Proofs/{ProductSyndrome,StarSyndrome,NullSyndrome,NearEdgeBudget}.lean "$dest/"
python3 - "$temp" <<'PY'
import re,sys
from pathlib import Path
p=Path(sys.argv[1]); done=set(); seq=[]
def visit(m):
    if m in done:return
    done.add(m)
    f=p / (m.replace('.','/')+'.lean')
    for n in re.findall(r'^import\s+(Matmul4x4\.\S+)',f.read_text(),re.M):visit(n)
    seq.append(f.relative_to(p).as_posix())
for m in ('ProductSyndrome','NearEdgeBudget'):
    visit('Matmul4x4.Proofs.'+m)
(p/'order').write_text('\n'.join(seq)+'\n')
PY
toolchain=$(cat ../../lean_proj/lean-toolchain)
export LEAN_PATH="$temp"
cd "$temp"
while read -r src; do
    lean "+$toolchain" -j1 --root="$temp" -o "${src%.lean}.olean" "$src"
done < order
lean "+$toolchain" -j1 "$here/work/Axioms.lean"
