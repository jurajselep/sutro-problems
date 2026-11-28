from pathlib import Path

src = next(Path("..").glob("attempt_0080*/candidate/lean/Matmul4x4/Proofs/ResidentCut.lean"))
dest = Path("candidate/lean/Matmul4x4/Proofs/ResidentCut.lean")
old = dest.read_text()
prior = src.read_text()
def block(start, end):
    return prior[prior.index(start):prior.index(end)]
new = old.replace(
    old[old.index("private theorem q_of_read"):old.index("private theorem mixed_of_step")],
    block("private theorem q_of_read", "private theorem mixed_of_step"),
)
namespace_end = "end Matmul4x4.Proofs.ResidentCut"
new = new.replace(namespace_end, "".join([
    block("private theorem cheap_mixed_at", "private theorem expected_quad"),
    block("private theorem cheap_output_indices_length_at", "private theorem cheap_output_indices_length ("),
    block("private theorem minDim_mono", "private theorem overlap ("),
    block("/-- The last product into a full output tier", "/-- The imported value occupies"),
    namespace_end,
]))
dest.write_text(new)
