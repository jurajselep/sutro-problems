import Matmul4x4.Proofs.ProjectedLifetime
import Matmul4x4.Proofs.LastEntryRead

namespace Matmul4x4.Proofs.ObservedLifetime

open Matmul4x4.Spec TierDecomp CutwidthM1
open Algebra Pigeonhole DependencyPaths SpaceTime RankLossPivots ProjectedLifetime

private theorem entry_read_live (ops : List Inst) (outs : List Nat) (a t : Nat)
    (hread : (∃ i, ops[t]? = some i ∧ a ∈ instSrcs i) ∨
      (t = ops.length ∧ a ∈ outs))
    (hprev : ∀ i ∈ ops.take t, instDst i ≠ a) :
    a ∈ liveAt ops outs := by
  rcases hread with ⟨i, hi, hsrc⟩ | ⟨rfl, hout⟩
  · apply List.mem_append_left
    induction ops generalizing t with
    | nil => simp at hi
    | cons j tail ih =>
      cases t with
      | zero =>
        have e : j = i := by simpa using hi
        subst j
        exact List.mem_append_left _ hsrc
      | succ k =>
        have hj : instDst j ≠ a := hprev j (by simp)
        apply List.mem_append_right
        exact List.mem_filter.mpr ⟨ih k (fun x hx => hprev x (by simp [hx]))
          (by simpa using hi), decide_eq_true (Ne.symm hj)⟩
  · apply List.mem_append_right
    apply List.mem_filter.mpr
    refine ⟨hout, decide_eq_true ?_⟩
    intro h
    obtain ⟨i, hi, he⟩ := List.mem_map.mp h
    exact hprev i (by simpa using hi) he

/-- Backward output demand identifies a physical observation of the same
entry version used by the rank-loss cut, including the exit case. -/
theorem demanded_live {ops : List Inst} {outs : List Nat} {a t : Nat}
    (last : LastEntryRead.lastEntryRead ops outs a = some t) :
    a ∈ liveAt ops outs := by
  obtain ⟨read, before⟩ := LastEntryRead.entryRead_is_read
    (LastEntryRead.lastEntryRead_spec last).1
  exact entry_read_live ops outs a t read before

/-- At cost saturation, every output-demanded entry version contributes an
independent observation to the rank-loss certificate with its head seed. -/
theorem demanded_independent (p : Program) (S charged t : Nat)
    (pre : List Inst) (head : Inst) (tail : List Inst)
    {m next f : Mem} {c cn cf : Nat}
    (hops : p.ops = pre ++ head :: tail)
    (hpre : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hhead : stepInst m c head = some (next,cn))
    (htail : runOps next cn tail = some (f,cf))
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hfull : ∀ u, InSpan linXorMod (SuffixTrace.pureReads m (head :: tail)) (unitVec u))
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (hkill : ∀ x ∈ SuffixTrace.pureReads next tail, dual x = false)
    (row col : Fin 4 → Fin 4) (coord : Fin 4 → Fin 32)
    (hpiv : ∀ j t : Fin 4, dual (iota (cOut (row j) (col j)) (coord t)) = (j == t))
    (last : LastEntryRead.lastEntryRead (head :: tail) p.outputs charged = some t)
    (budget : opsReadsAbove S p + exitReadsAbove S p < 36 - S) :
    let project := rankLossProjection dual coord
    ¬ InSpan portSpace
      (remainingPorts project m (head :: tail) p.outputs charged ++
        [project ((memGet next (instDst head)).getD [])])
      (project ((memGet m charged).getD [])) := by
  dsimp only
  intro dependent
  exact (Nat.not_le_of_lt budget)
    (critical_cut_with_redundant_port p S charged pre head tail
      hops hpre hhead htail hcol hfull dual hz ha hkill row col coord hpiv
      (demanded_live last) dependent)

end Matmul4x4.Proofs.ObservedLifetime
