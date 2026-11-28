#!/bin/bash
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
exec ../../.venv/bin/python work/suffix_cp.py "$@"
