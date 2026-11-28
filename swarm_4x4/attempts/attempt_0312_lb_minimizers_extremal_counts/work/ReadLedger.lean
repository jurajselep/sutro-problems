import Matmul4x4.Proofs.EntranceLoss
import Matmul4x4.Proofs.WideProducerCut

namespace Matmul4x4.Proofs.SameTraceJoin

open Matmul4x4.Spec TierDecomp Algebra SpaceTime FourUse LoomisWhitney SuffixTrace

/-- The three permanent-write blocks and the two rank-loss blocks partition
    the same occurrences. Applying this to the quadratic-zero predicate
    identifies the entrance budget with the sum of the MUL and non-MUL counters. -/
theorem shared_read_total (p : Program) (P : Poly → Prop) (S : Nat)
    (first middle last before after : List Inst)
    {m n f b g : Mem} {c d cf cb cg : Nat}
    (hparts : p.ops = first ++ middle ++ last)
    (hcut : p.ops = before ++ after)
    (hwhole : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hfirst : runOps (List.zip p.inputs (symbolicInputs 4)) 0 first = some (m,c))
    (hmiddle : runOps m c middle = some (n,d))
    (hlast : runOps n d last = some (f,cf))
    (hbefore : runOps (List.zip p.inputs (symbolicInputs 4)) 0 before = some (b,cb))
    (hafter : runOps b cb after = some (g,cg)) :
    traceCount P S (List.zip p.inputs (symbolicInputs 4)) first +
        traceCount P S m middle + traceCount P S n last =
      traceCount P S (List.zip p.inputs (symbolicInputs 4)) before +
        traceCount P S b after := by
  rw [hparts, List.append_assoc] at hwhole
  obtain ⟨m',c',hfirst',hrest⟩ := runOps_append first (middle ++ last) hwhole
  rw [hfirst, Option.some.injEq, Prod.mk.injEq] at hfirst'
  obtain ⟨rfl,rfl⟩ := hfirst'
  have left := traceCount_append P S first (middle ++ last) hfirst hrest
  rw [← List.append_assoc, ← hparts,
    traceCount_append P S middle last hmiddle hlast, ← Nat.add_assoc] at left
  have right := traceCount_append P S before after hbefore hafter
  rw [← hcut] at right
  exact left.symm.trans right

end Matmul4x4.Proofs.SameTraceJoin
