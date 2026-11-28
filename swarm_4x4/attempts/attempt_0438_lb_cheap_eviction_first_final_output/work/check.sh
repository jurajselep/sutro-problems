#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
base=$(realpath ../attempt_0196_lb_minimizers_parallel_character_replay/work/replay/.lake/build/lib/lean/Matmul4x4)
mkdir -p work/olean/Matmul4x4/Proofs
for file in "$base"/Proofs/*.olean; do
  link="work/olean/Matmul4x4/Proofs/${file##*/}"
  if [ ! -e "$link" ]; then ln -s "$file" "$link"; fi
done
for item in Locked UpperBound.olean; do
  if [ ! -e "work/olean/Matmul4x4/$item" ]; then
    ln -s "$base/$item" "work/olean/Matmul4x4/$item"
  fi
done
python3 work/eviction.py | tee work/eviction.log
python3 work/relay.py | tee work/relay.log
python3 work/relay.py clean | tee work/clean_relay.log
bash work/lean.sh --root=candidate/lean -o work/olean/Matmul4x4/Proofs/LastEntryRead.olean candidate/lean/Matmul4x4/Proofs/LastEntryRead.lean
bash work/lean.sh --root=candidate/lean -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
bash work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean | tee work/gate.log
python3 work/mk_audit.py
python3 work/mk_audit.py relay
bash work/lean.sh work/PermanentEncoding.lean | tee work/audit.log
bash work/lean.sh work/RelayEncoding.lean | tee work/relay_audit.log
python3 work/mk_audit.py clean_relay
bash work/lean.sh work/CleanRelayEncoding.lean | tee work/clean_relay_audit.log
