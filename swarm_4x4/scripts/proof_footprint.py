"""Measure the complete local import closure of a Lean theorem in a reproducible order."""
import argparse
import json
import lzma
import re
from pathlib import Path


def measure(root, entry="Matmul4x4.LowerBound"):
    stack = [entry]
    files = {}
    while stack:
        name = stack.pop()
        if name in files:
            continue
        path = root.joinpath(*name.split(".")).with_suffix(".lean")
        if name.startswith("Matmul4x4.Locked."):
            path = Path(__file__).resolve().parents[1] / "lean_proj" / path.relative_to(root)
        data = path.read_bytes()
        files[name] = data
        for imports in re.findall(r"^(?:(?:public|private|meta)\s+)*import\s+([^\n]+)", data.decode(), re.M):
            for dependency in imports.split("--", 1)[0].split():
                if dependency.startswith("Matmul4x4.") or dependency == "Matmul4x4":
                    stack.append(dependency)
    payload = b"".join(name.encode() + b"\0" + files[name] + b"\0" for name in sorted(files))
    return dict(modules=len(files), lines=sum(len(v.splitlines()) for v in files.values()),
                source_bytes=sum(map(len,files.values())), xz_bytes=len(lzma.compress(payload, preset=6)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("roots", nargs="+", type=Path)
    for root in parser.parse_args().roots:
        print(json.dumps({"root": str(root), **measure(root)}))
