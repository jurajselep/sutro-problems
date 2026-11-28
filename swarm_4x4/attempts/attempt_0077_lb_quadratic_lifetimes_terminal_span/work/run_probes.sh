#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
export PYTHONPATH="$(realpath ../../..)" PYTHONDONTWRITEBYTECODE=1
base='--exact-tier-one --arrival --operand-charge --copy-charge'
printf '%s\n' "437 $base" "437 $base --min-q4=2" "437 $base --min-products=37" | ../../scripts/extremal-scan batch
../../.venv/bin/python work/scan_terminal.py
python3 work/terminal_rank.py
python3 work/build_terminal.py
python3 work/audit_terminal.py
../../.venv/bin/python work/color_terminal.py
