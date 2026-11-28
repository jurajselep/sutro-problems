"""Build the native SSA repair engine with the three-event mutation."""
from pathlib import Path
import subprocess

work = Path(__file__).resolve().parent
base = next(work.parent.parent.glob("attempt_0353*/work/guarded.cpp"))
source = base.read_text()
needle = "bool propose(ConcreteProg& p, const TraceInfo& trace, Rng& rng, int mode) {"
patch = (work/"capture_cycle.inc").read_text() + "\n" + needle + """
    if (rng.bounded(100) < 31) return mut_capture_cycle(p, trace, rng);
"""
assert source.count(needle) == 1
source = source.replace(needle, patch)
source = source.replace("1.15 : 1.8", "0.75 : 1.3")
source = source.replace('++pool_sizes[cost];','''++pool_sizes[cost];
        if (cost <= initial_cost && pool_sizes[cost] <= 64)
            std::ofstream(std::string(argv[4]) + ".pool", std::ios::app)
                << cost << '|' << pool_sizes[cost] << '\\n' << ir << "END\\n";''')
out = work/"cycle.cpp"
out.write_text(source)
subprocess.run(["g++", "-std=c++20", "-O3", "-pthread", str(out), "-o", str(work/"cycle")],check=True)
