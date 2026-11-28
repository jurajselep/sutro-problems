import Matmul4x4.Proofs.DeadlineQuotient
import Matmul4x4.Proofs.NestedOriginalResidency

namespace Matmul4x4.Proofs.DeadlineOriginalBudget

open Matmul4x4.Spec
open Algebra Pigeonhole TierDecomp SpaceTime FourUse LoomisWhitney CutwidthM1
open DependencyPaths DeadlineQuotient

/-- A quotient certificate is tied to the actual starting and ending memories
    of a contiguous window of the program. -/
structure Window (S : Nat) (p : Program) (ops suffix : List Inst)
    (start mid final : Mem) (pivots : List (Nat → Bool)) where
  project : QuadForm → Nat → Bool
  zero : project qZero = portSpace.zero
  add : ∀ x y, project (qAdd x y) = portSpace.add (project x) (project y)
  startZero : ∀ a v, a ≤ S → memGet start a = some v → project (qOfPoly v) = portSpace.zero
  carryZero : ∀ a ∈ liveAt suffix p.outputs, ∀ v,
    S < a → memGet mid a = some v → project (qOfPoly v) = portSpace.zero
  products : ProductsKilled (· ≤ S) (fun v => project (qOfPoly v) = portSpace.zero) start ops
  laterProducts : ProductsKilled (fun _ => True)
    (fun v => project (qOfPoly v) = portSpace.zero) mid suffix
  independent : ∀ i j, i < pivots.length → j < pivots.length →
    nthDef portSpace.zero pivots i j = (i == j)
  outputs : ∀ w ∈ pivots, ∃ a ∈ p.outputs, ∃ v, memGet final a = some v ∧ w = project (qOfPoly v)

theorem Window.bound {S : Nat} {p : Program} {ops suffix : List Inst}
    {start mid final : Mem} {c cm cf : Nat} {pivots : List (Nat → Bool)}
    (w : Window S p ops suffix start mid final pivots)
    (run : runOps start c ops = some (mid, cm))
    (later : runOps mid cm suffix = some (final, cf)) :
    pivots.length ≤ traceCount isQNonZero S start ops :=
  window_read_bound S ops suffix w.project w.zero w.add run later w.startZero
    p.outputs w.carryZero w.products w.laterProducts pivots w.independent w.outputs

/-- Original input versions require their own pure instruction reads, even
    when the address subsequently holds a quadratic or an output. -/
theorem original_ports (S : Nat) (p : Program) (valid : ValidMatmul4x4 p) :
    countGt S p.inputs ≤ traceCount isQZero S (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  obtain ⟨len, _, nd, final, cost, run, out⟩ := unpack_valid p valid
  let init := List.zip p.inputs (symbolicInputs 4)
  let high := p.inputs.filter (fun a => decide (S < a))
  have hnd : NoDup high := noDup_filter _ nd
  have hgt : ∀ a ∈ high, S < a := fun a h => of_decide_eq_true (mem_filter_imp _ h).2
  have hinit : ∀ a ∈ high, a ∉ ([] : List Nat) → ∃ v, memGet init a = some v ∧ isQZero v := by
    intro a ha _
    obtain ⟨v, hv⟩ := memGet_zip_of_mem_keys (show p.inputs.length = (symbolicInputs 4).length by
      rw [len]; rfl) (mem_filter_imp _ ha).1
    exact ⟨v, hv, (initMem_validDeg_and_qZero p.inputs a v hv).2⟩
  have bounds := wr_add_unw_le_traceQZero S p.ops hnd hgt init [] hinit
  have perInput : ∀ a ∈ high, 1 ≤
      traceUnwNonMulHits a init [] p.ops + traceUnwMulHits a init [] p.ops := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := exists_nthDef_of_mem 0 p.inputs (mem_filter_imp _ ha).1
    have budget := unw_input_4read p len run out ⟨j, by omega⟩
    dsimp only at budget
    dsimp only [init]
    omega
  have summed := sumList_le _ _ high perInput
  rw [sumList_const, Nat.one_mul, sumList_add] at summed
  have eq : high.length = countGt S p.inputs := filter_gt_len_eq_countGt S p.inputs
  change countGt S p.inputs ≤ traceCount isQZero S init p.ops
  rw [traceQZero_eq_nonMul_add_mul]
  omega

private theorem join_runs (first second : List Inst)
    {m mid f : Mem} {c cm cf : Nat}
    (hfirst : runOps m c first = some (mid, cm))
    (hsecond : runOps mid cm second = some (f, cf)) :
    runOps m c (first ++ second) = some (f, cf) := by
  induction first generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hfirst
    obtain ⟨rfl, rfl⟩ := hfirst
    exact hsecond
  | cons i rest ih =>
    simp only [runOps, List.cons_append] at hfirst ⊢
    cases h : stepInst m c i with
    | none => simp [h] at hfirst
    | some pair =>
      obtain ⟨next, cn⟩ := pair
      rw [h] at hfirst
      exact ih hfirst

/-- Two adjacent certificates, original-input reads, and exits spend
    disjoint occurrences in the same weighted tier of the same program. -/
theorem two_windows (S : Nat) (p : Program) (valid : ValidMatmul4x4 p)
    {pre a b suffix : List Inst} {m ma mb f : Mem} {c ca cb cf : Nat}
    (split : p.ops = pre ++ (a ++ b) ++ suffix)
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (ha : runOps m c a = some (ma,ca))
    (hb : runOps ma ca b = some (mb,cb))
    (hf : runOps mb cb suffix = some (f,cf))
    {x y : List (Nat → Bool)}
    (wx : Window S p a (b ++ suffix) m ma f x)
    (wy : Window S p b suffix ma mb f y) :
    x.length + y.length + countGt S p.inputs + exitReadsAbove S p ≤
      opsReadsAbove S p + exitReadsAbove S p := by
  have hrs := join_runs b suffix hb hf
  have hwin := add_window_bounds S x.length y.length a b ha hb
    (wx.bound ha hrs) (wy.bound hb hf)
  have hab := join_runs a b ha hb
  have hpab := join_runs pre (a ++ b) hp hab
  have heq := traceCount_append isQNonZero S pre (a ++ b) hp hab
  have heq' := traceCount_append isQNonZero S (pre ++ (a ++ b)) suffix hpab hf
  have ⟨_,_,_,_,_,run,_⟩ := unpack_valid p valid
  have total := opsReadsAbove_eq_two_split S p.ops run
  have hon := original_ports S p valid
  have accounted : traceCount isQNonZero S (List.zip p.inputs (symbolicInputs 4)) p.ops =
      traceCount isQNonZero S (List.zip p.inputs (symbolicInputs 4)) pre +
      traceCount isQNonZero S m (a ++ b) + traceCount isQNonZero S mb suffix := by
    rw [split, heq', heq]
  rw [accounted] at total
  change _ ≤ sumList (fun i => countGt S (instSrcs i)) p.ops + _
  omega

/-- At the saturated rank-loss cut, the same memory supports the
    original-version occupancy bounds and a zero prefix deadline charge. -/
theorem tight_cut (p : Program) (valid : ValidMatmul4x4 p)
    (tight : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    ∃ pre i tail m c f cf,
      p.ops = pre ++ i :: tail ∧
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c) ∧
      runOps m c (i :: tail) = some (f,cf) ∧
      (∀ lo width, 1 ≤ lo → lo + width ≤ 26 →
        let perm := NestedOriginalResidency.Permanent p (i :: tail)
        let need := NestedOriginalResidency.Needed p (i :: tail)
        let quad := fun a => need a ∧ NestedOriginalResidency.NonzeroQuad m a
        let dst := fun a => a = instDst i
        NestedOriginalResidency.bandCount lo width perm +
          NestedOriginalResidency.bandCount lo width need = width ∧
        NestedOriginalResidency.bandCount lo width perm +
          NestedOriginalResidency.bandCount lo width quad +
          NestedOriginalResidency.bandCount lo width (NestedOriginalResidency.Original p pre) +
          NestedOriginalResidency.bandCount lo width (fun a => dst a ∧
            ¬ NestedOriginalResidency.Original p pre a) ≤ width) ∧
      (∀ x, Window 25 p pre (i :: tail) (List.zip p.inputs (symbolicInputs 4)) m f x →
        x = []) := by
  obtain ⟨pre,i,tail,m,c,next,cn,f,cf,split,hp,hs,hf,_,_,_,zero,mul,self,_,_,
    fill,_,_,_,quad,_⟩ := EvictionCharge.tight_boundary p valid 25 (by decide) (by omega)
  have post : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps, hs] using hf
  have quad' : NestedOriginalResidency.NonzeroQuad next (instDst i) := by
    simpa [EvictionCharge.quadResident, NestedOriginalResidency.NonzeroQuad] using quad
  refine ⟨pre,i,tail,m,c,f,cf,split,hp,post,?_,?_⟩
  · intro lo width hlo hhi
    obtain ⟨_, exactFill, _, original⟩ :=
      NestedOriginalResidency.common_cut p valid split hp hs mul self quad' lo width
    refine ⟨exactFill ?_, original⟩
    intro a ha
    obtain ⟨j, hj, eq⟩ := List.mem_range'.mp ha
    exact (mem_dedupNat _).mpr (fill a (by omega) (by omega))
  · intro x w
    have bound := w.bound hp post
    have count := opsReadsAbove_eq_two_split 25 pre hp
    rw [sumList_ops_eq_countGt_allSrcs, zero] at count
    exact List.length_eq_zero_iff.mp (by omega)

end Matmul4x4.Proofs.DeadlineOriginalBudget
