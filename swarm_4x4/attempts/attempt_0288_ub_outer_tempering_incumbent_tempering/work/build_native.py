"""Build the schedule engine with a compound adjoint seam neighborhood."""
from pathlib import Path
import subprocess

work = Path(__file__).resolve().parent
source = next(work.parent.parent.glob("attempt_0055*/work/search.cpp")).read_text()
source = source.replace("bool propose(ConcreteProg& p", (work/"seam_move.inc").read_text()+"\nbool propose(ConcreteProg& p")
source = source.replace(
    "    int move = rng.bounded(100);\n    if (mode >= 3",
    "    if (mode >= 4 && rng.bounded(100) < 24) return mut_adjoint_seam(p, trace, rng);\n"
    "    int move = rng.bounded(100);\n    if (mode >= 3",
)
source = source.replace("    const auto phase = step % 60000;",
    "    const auto cycle = mode >= 5 ? 280000 : 60000;\n    const auto phase = step % cycle;")
source = source.replace(
    "        auto candidate = current;",
    "        if (mode >= 5) temperature = phase < 80000 ? 0.0 : 1.35 * (cycle - phase) / (cycle - 80000);\n"
    "        auto candidate = current;",
)
source = source.replace(
    "        const int delta = next_cost - cost;",
    "        if (mode == 6) {\n"
    "            int relay_copies = 0;\n"
    "            for (int i = 0; i < candidate.n_ops; ++i)\n"
    "                if (candidate.ops[i].kind == OP_COPY && next_trace.sem_tag[32+i] == tag_input(19))\n"
    "                    ++relay_copies;\n"
    "            if (relay_copies < 2) continue;\n"
    "        }\n"
    "        const int delta = next_cost - cost;",
)
path = work/"adjoint_engine.cpp"
path.write_text(source)
subprocess.run(["g++","-std=c++20","-O3","-march=native",str(path),"-o",str(work/"adjoint_engine")],check=True)
