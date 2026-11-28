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
source = source.replace("int main(int argc", (w/"native_guard.inc").read_text()+"\nint main(int argc")
source = source.replace("if (argc != 6)", "if (argc != 7)")
source = source.replace("    Rng rng(std::stoull(argv[2]));", """    const auto control = parse_concrete_ir(read_text_file(argv[6]));
    TraceInfo reference;
    if (!build_trace_info(control, reference)) return 7;
    auto [old_math,old_routes] = adjoint_signatures(control,reference);
    Rng rng(std::stoull(argv[2]));""")
source = source.replace("        const auto ir = emit_concrete_ir(current);",
                        """        auto [math,routes] = adjoint_signatures(current,trace);
        if (math == old_math || routes == old_routes) continue;
        const auto ir = emit_concrete_ir(current);""")
source = source.replace("bool propose(ConcreteProg", (w/"dual_graft.inc").read_text()+"\nbool propose(ConcreteProg")
source = source.replace("    if (mode >= 4 && rng.bounded(100) < 12)",
                        "    if (mode >= 6 && rng.bounded(100) < 14) return mut_dual_graft(p, trace, rng);\n"
                        "    if (mode >= 4 && rng.bounded(100) < 12)")
source = source.replace("(mode == 4 ? 1.15 : 1.8)", "(mode == 6 ? 0.85 : 1.4)")
path = w/"dual.cpp"
path.write_text(source)
subprocess.run(["g++","-O3","-march=native","-std=c++20",str(path),"-o",str(w/"dual")],check=True)
