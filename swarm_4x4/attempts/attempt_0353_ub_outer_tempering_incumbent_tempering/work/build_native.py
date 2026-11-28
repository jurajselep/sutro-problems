from pathlib import Path
import subprocess
w = Path(__file__).resolve().parent
p = next(w.parent.parent.glob("attempt_0055*/work/search.cpp"))
source = p.read_text()
source = source.replace("    int move = rng.bounded(100);\n    if (mode >= 3", """    if (mode >= 4 && rng.bounded(100) < 12) {
        auto proposal = p;
        if (!mut_contraction_swap(proposal, trace, rng, 44)) return false;
        TraceInfo swapped;
        if (!build_trace_info(proposal, swapped)) return false;
        mut_restage(proposal, swapped, rng);
        p = proposal;
        return true;
    }
    int move = rng.bounded(100);
    if (mode >= 3""")
source = source.replace("step % 60000","step % 180000")
source = source.replace("phase < 35000 ? 0.0","phase < 40000 ? 0.0")
source = source.replace("(mode == 0 ? 0.55 : 1.15) * (60000 - phase) / 25000.0",
                        "(mode == 4 ? 1.15 : 1.8) * (180000 - phase) / 140000.0")
path = w/"native.cpp"
path.write_text(source)
subprocess.run(["g++","-O3","-march=native","-std=c++20",str(path),"-o",str(w/"native")],check=True)
