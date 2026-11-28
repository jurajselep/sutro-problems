import Matmul4x4.Proofs.DependencyPaths
import Matmul4x4.Proofs.SuffixTrace

namespace Matmul4x4.Proofs.RankLossGates

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.DependencyPaths Matmul4x4.Proofs.CutwidthM1

private theorem dual_scaled_zero (dual : LinVec → Bool) (hz : dual vZero = false)
    {x : LinVec} (hx : dual x = false) (b : Bool) : dual (vScale b x) = false := by
  cases b
  · exact hz
  · have he : vScale true x = x := by funext i; simp [vScale]
    exact he ▸ hx

private theorem product_projects_zero (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (hz : dual vZero = false) (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    {m next : Mem} {c nextCost d s t : Nat}
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hs : stepInst m c (.mul d s t) = some (next,nextCost))
    (hk : ∀ a v, a ∈ instSrcs (.mul d s t) → memGet m a = some v →
      qOfPoly v = qZero → dual (lOfPoly v) = false)
    {v : Poly} (hv : memGet next d = some v) :
    rankLossProjection dual coord v = portSpace.zero := by
  obtain ⟨x,y,z,hx,hy,hprod,rfl⟩ := stepInst_mul_inv hs
  simp only [memGet_memSet_eq,Option.some.injEq] at hv
  subst v
  obtain ⟨_,hl,hq,hclean⟩ := polyMulChecked_props (hd s x hx) (hd t y hy) hprod
  have hzero : ∀ k, dual (iota (qOfPoly z) k) = false := by
    intro k
    by_cases hqz : qOfPoly z = qZero
    · rw [hqz]; exact hz
    · obtain ⟨hx₀,hy₀⟩ := hclean hqz
      have hu := hk s x (by simp [instSrcs]) hx hx₀
      have hw := hk t y (by simp [instSrcs]) hy hy₀
      rw [hq,iota_wedge,ha,dual_scaled_zero dual hz hw,dual_scaled_zero dual hz hu]
      rfl
  funext j
  change rankLossProjection dual coord z j = false
  by_cases hj : j < 32
  · simp [rankLossProjection, hj, hl, vZero]
  · simp [rankLossProjection, hj, hzero]

/-- Above the head, all projected product seeds vanish if the dual
annihilates the tail pure reads. -/
theorem critical_gate (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (hz : dual vZero = false) (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (head : Inst) (tail : List Inst) (outs : List Nat) {m next : Mem} {c nextCost : Nat}
    (hs : stepInst m c head = some (next,nextCost))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hk : ∀ x ∈ SuffixTrace.pureReads next tail, dual x = false)
    (seeds : List (Nat → Bool))
    (hhead : isMulInst head = true → instDst head ∈ liveAt tail outs →
      InSpan portSpace seeds (rankLossProjection dual coord ((memGet next (instDst head)).getD []))) :
    ∀ pre i rest m₁ m₂ c₁ c₂, head :: tail = pre ++ i :: rest →
      runOps m c pre = some (m₁,c₁) → stepInst m₁ c₁ i = some (m₂,c₂) →
      instDst i ∈ liveAt rest outs → MulPorts (rankLossProjection dual coord)
        seeds i m₁ m₂ := by
  intro pre i rest m₁ m₂ c₁ c₂ hpost hpre hstep hlive
  cases pre with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at hpost
    obtain ⟨rfl,rfl⟩ := hpost
    simp only [runOps,Option.some.injEq,Prod.mk.injEq] at hpre
    obtain ⟨rfl,rfl⟩ := hpre
    rw [hs, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl,rfl⟩ := hstep
    intro hmul v hv
    simpa only [hv, Option.getD_some] using hhead hmul hlive
  | cons j pre =>
    simp only [List.cons_append,List.cons.injEq] at hpost
    obtain ⟨rfl,htail⟩ := hpost
    simp only [runOps,hs] at hpre
    have hvd := runOps_preserves_validDeg pre hpre (stepInst_preserves_validDeg hd hs)
    intro hmul v hv
    cases i with
    | mul d s t =>
      have hz' := product_projects_zero dual coord hz ha hvd hstep
        (fun a w ha' hw hq => hk _ (htail ▸ SuffixTrace.read_mem pre rest hpre hstep ha' hw hq)) hv
      rw [hz']
      exact inSpan_zero portSpace _
    | add | sub | copy => contradiction

/-- Allow the projected head destination as a single free seed. -/
theorem single_seed_gate (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (hz : dual vZero = false) (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (head : Inst) (tail : List Inst) (outs : List Nat) {m next : Mem} {c nextCost : Nat}
    (hs : stepInst m c head = some (next,nextCost))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hk : ∀ x ∈ SuffixTrace.pureReads next tail, dual x = false) :
    ∀ pre i rest m₁ m₂ c₁ c₂, head :: tail = pre ++ i :: rest →
      runOps m c pre = some (m₁,c₁) → stepInst m₁ c₁ i = some (m₂,c₂) →
      instDst i ∈ liveAt rest outs → MulPorts (rankLossProjection dual coord)
        [rankLossProjection dual coord ((memGet next (instDst head)).getD [])] i m₁ m₂ :=
  critical_gate dual coord hz ha head tail outs hs hd hk [_]
    (fun _ _ => inSpan_mem portSpace _ (List.Mem.head _))

end Matmul4x4.Proofs.RankLossGates
