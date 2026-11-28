#!/bin/bash
export PYTHONPATH=../../..
exec ../../.venv/bin/python -B work/window.py "$@"
