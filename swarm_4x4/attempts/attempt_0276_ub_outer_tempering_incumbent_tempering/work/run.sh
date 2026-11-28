#!/bin/bash
tag=$1
shift
bash work/window.sh --output "work/$tag.ir" "$@" >"work/$tag.log" 2>&1
