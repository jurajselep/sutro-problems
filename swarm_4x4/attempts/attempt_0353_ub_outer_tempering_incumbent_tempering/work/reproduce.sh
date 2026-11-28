#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
py=../../.venv/bin/python
case "${1:-check}" in
    check)
        bash work/check.sh "${2:-candidate/best_4x4.ir}"
        "$py" work/audit.py "${2:-candidate/best_4x4.ir}"
        ;;
    wave)
        "$py" work/adjoint.py "${2:-75}"
        ;;
    packet)
        "$py" work/packet.py scaffold work/packet_replay.ir "${2:-135}"
        "$py" work/build_guarded.py
        work/guarded work/packet_replay.ir 35301 120 work/native_packet_replay 4 work/incumbent.ir
        ;;
    *) exit 2 ;;
esac
