"""Pack native IR emissions and remove the loose copies after verifying the archive."""
from pathlib import Path
import tarfile

paths = []
for name in ("probe", "native", "stages", "window"):
    for row in Path(f"work/{name}.pool").read_text().splitlines():
        path = Path(row.split()[0])
        assert path.parent == Path("work") and path.suffix == ".ir"
        paths.append(path)

archived = Path("work/scored_ir.tar.gz")
with tarfile.open(archived, "w:gz", compresslevel=2) as tar:
    for path in paths:
        tar.add(path, arcname=str(path))
with tarfile.open(archived, "r|gz") as tar:
    count = 0
    for item, path in zip(tar, paths, strict=True):
        assert item.name == str(path)
        with tar.extractfile(item) as stored:
            assert stored.read() == path.read_bytes()
        count += 1
assert count == len(paths)
for path in paths:
    path.unlink()
print(f"Verified and packed {count} scored IRs in {archived}")
