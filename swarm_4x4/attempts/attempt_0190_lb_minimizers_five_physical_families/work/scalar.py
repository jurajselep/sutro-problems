"""Emit the finite case split over bounded major and near character counts."""
from pathlib import Path
root=Path(__file__).resolve().parent.parent
parts=["""import Matmul4x4.Proofs.FiveFamilyTypes
set_option maxHeartbeats 4000000
namespace Matmul4x4.Proofs.FiveFamilyCuts
open FiveFamilyCounts

/-- All scalar inputs are counts on a single physical endpoint multigraph. -/
structure Counts (P c D N B Z H U F : Nat) : Prop where
  incidence : D+N+B=2*P
  frequent : 2*c≤B
  visibility : 480+2*H+U+2*B+c+8*Z≤4*D+8*P
  failures : F≤(2+B)*U
  tight : 480+2*H+U+2*B+c+8*Z=4*D+8*P → 0<U → F+c*(U-1)≤(2+B)*U
  leaves : (D-N-Z)*(2-H)≤F
  two : H=2 → 7*32≤7*N+4*F
  three : H=3 → 32≤N+F
  four : H=4 → U=0 → B=0 → 32≤N ∨ 320≤4*(D-N)+9*N
"""]
for p,c,d in [(36,0,50),(36,1,51),(37,2,50),(38,2,48),(40,2,43)]:
    hmax=(4*d+8*p-480-5*c)//2
    parts.append(f"""
private theorem case{p}_{c} (N B Z H U F : Nat)
    (h : Counts {p} {c} {d} N B Z H U F) : False := by
  obtain ⟨inc, freq, vis, fail, sat, leaf, two, three, four⟩ := h
  have hcases : {' ∨ '.join(f'H={i}' for i in range(hmax+1))} := by omega
  rcases hcases with {'|'.join(['rfl']*(hmax+1))}
""")
    for i in range(hmax+1):
        umax=4*d+8*p-480-5*c-2*i
        parts.append(f"  · have ucases : {' ∨ '.join(f'U={j}' for j in range(umax+1))} := by omega\n")
        if i==2:parts.append("    have cut := two rfl\n")
        if i==3:parts.append("    have cut := three rfl\n")
        if i==4:parts.append("    have cut := four rfl (by omega) (by omega)\n")
        parts.append(f"    rcases ucases with {'|'.join(['rfl']*(umax+1))}\n")
        parts.append(f"    all_goals first | omega | (by_cases e : 480+2*{i}+_+2*B+{c}+8*Z=4*{d}+8*{p}; skip)\n" if False else "")
        for j in range(umax+1):
            # After substituting both literal counts, every remaining inequality is linear.
            parts.append("    · " if umax else "    ")
            parts.append("first | omega | (have fine := sat (by omega) (by decide); omega)\n" if j else "omega\n")
parts.append("""
theorem impossible (P c D N B Z H U F : Nat) (fam : Family P c D)
    (h : Counts P c D N B Z H U F) : False := by
  rcases fam with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals first | exact case36_0 _ _ _ _ _ _ h | exact case36_1 _ _ _ _ _ _ h |
    exact case37_2 _ _ _ _ _ _ h | exact case38_2 _ _ _ _ _ _ h | exact case40_2 _ _ _ _ _ _ h

end Matmul4x4.Proofs.FiveFamilyCuts
""")
(root/'candidate/lean/Matmul4x4/Proofs/FiveFamilyCuts.lean').write_text(''.join(parts))
