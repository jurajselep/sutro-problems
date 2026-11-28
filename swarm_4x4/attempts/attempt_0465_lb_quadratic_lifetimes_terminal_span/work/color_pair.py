from pathlib import Path
import runpy

source = next(Path("..").glob("attempt_0441_*/work/color_controls.py"))
color = runpy.run_path(str(source))["color"]
for path in (Path("work/torsion.ir"), Path("work/primitive.ir"), Path("work/two_generators.ir")):
    print(path.name, color(path), flush=True)
