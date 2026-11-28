import Matmul4x4.Proofs.FourUse
import Matmul4x4.Proofs.CutwidthM1
import Matmul4x4.Proofs.BackwardQuadraticReads

/- Coefficient parity and physical ancestry, from attempt 0311. -/
namespace Matmul4x4.Proofs.CoefficientOrigins

open Spec Algebra SpaceTime TierDecomp Pigeonhole FourUse CutwidthM1

def component (u v : Fin 32) (m : Mem) (a : Nat) : Bool :=
  qOfPoly ((memGet m a).getD []) u v

private def setBit (bits : Nat → Bool) (d : Nat) (b : Bool) : Nat → Bool :=
  fun a => if a = d then b else bits a

private def transition (u v : Fin 32) (inject : Bool) (next : Mem)
    (bits : Nat → Bool) : Inst → Nat → Bool
  | .copy d s => setBit bits d (bits s)
  | .add d s t | .sub d s t => setBit bits d (bxor (bits s) (bits t))
  | .mul d _ _ => setBit bits d (inject && component u v next d)

private def replay (u v : Fin 32) (inject : Bool) :
    List Inst → Mem → (Nat → Bool) → Nat → Bool
  | [], _, bits => bits
  | i :: rest, m, bits =>
      match stepInst m 0 i with
      | none => fun _ => false
      | some (next, _) => replay u v inject rest next (transition u v inject next bits i)

/-- The selected output coefficient routed from the cut, with every new multiplication muted. -/
def retained (u v : Fin 32) (m : Mem) (post : List Inst) (out : Nat) : Bool :=
  replay u v false post m (component u v m) out

/-- The selected output coefficient routed from fresh multiplications with the cut erased. -/
def recomputed (u v : Fin 32) (m : Mem) (post : List Inst) (out : Nat) : Bool :=
  replay u v true post m (fun _ => false) out

private theorem component_step (u v : Fin 32) {m next : Mem} {c c' : Nat} {i : Inst}
    (hs : stepInst m c i = some (next,c')) :
    transition u v true next (component u v m) i = component u v next := by
  funext a
  by_cases h : a = instDst i
  · cases i with
    | copy d s =>
      obtain ⟨x,hx,hm⟩ := stepInst_copy_inv hs
      subst a
      simp [transition, setBit, component, instDst, hm, hx, memGet_memSet_eq]
    | add d s t =>
      obtain ⟨x,y,hx,hy,hm⟩ := stepInst_add_inv hs
      subst a
      simp [transition, setBit, component, instDst, hm, hx, hy, memGet_memSet_eq,
        qOfPoly_polyAdd, qAdd]
    | sub d s t =>
      obtain ⟨x,y,hx,hy,hm⟩ := stepInst_sub_inv hs
      subst a
      simp [transition, setBit, component, instDst, hm, hx, hy, memGet_memSet_eq,
        qOfPoly_polySub, qAdd]
    | mul d s t =>
      subst a
      simp [transition, setBit, instDst]
  · have he := stepInst_other_eq hs h
    cases i <;> simp only [instDst] at h <;> simpa [transition, setBit, h, component] using
      congrArg (fun val : Option Poly => qOfPoly (val.getD []) u v) he.symm

private theorem transition_split (u v : Fin 32) (n : Mem) (a b : Nat → Bool) (i : Inst) :
    transition u v true n (fun d => bxor (a d) (b d)) i = fun d =>
      bxor (transition u v false n a i d) (transition u v true n b i d) := by
  funext d
  cases i <;> simp only [transition, setBit] <;> split
  all_goals try simp [false_bxor]
  all_goals rename_i s t _
  all_goals cases a s <;> cases a t <;> cases b s <;> cases b t <;> rfl

private theorem replay_split (u v : Fin 32) (post : List Inst)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (a b : Nat → Bool) (hab : (fun d => bxor (a d) (b d)) = component u v m) :
    ∀ d, component u v f d = bxor (replay u v false post m a d) (replay u v true post m b d) := by
  induction post generalizing m c a b with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    intro d
    exact (congrFun hab d).symm
  | cons i rest ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨n,cn⟩ := state
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have hnext := component_step u v hs
      rw [← hab, transition_split] at hnext
      simpa only [replay, hs0] using ih hr _ _ hnext

theorem output_split (u v : Fin 32) (post : List Inst)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf)) (d : Nat) :
    component u v f d = bxor (retained u v m post d) (recomputed u v m post d) :=
  replay_split u v post hr _ _ (funext fun _ => bxor_false _) d

/-- A read of a cut version occurs before a write to that address. A stable
    output supplies the corresponding exit occurrence. -/
def cutRead (post : List Inst) (out a : Nat) : Prop :=
  (∃ pre i rest, post = pre ++ i :: rest ∧ a ∈ instSrcs i ∧ a ∉ pre.map instDst) ∨
    (a = out ∧ a ∉ post.map instDst)

private theorem cutRead_cons {i : Inst} {rest : List Inst} {out a : Nat}
    (hne : a ≠ instDst i) (h : cutRead rest out a) : cutRead (i :: rest) out a := by
  rcases h with ⟨pre,j,tail,he,hs,hn⟩ | ⟨rfl,hn⟩
  · exact Or.inl ⟨i :: pre,j,tail,by simp [he],hs,by simp [hne,hn]⟩
  · exact Or.inr ⟨rfl, by simp [hne,hn]⟩

private theorem headRead {i : Inst} {rest : List Inst} (out : Nat) {a : Nat}
    (hs : a ∈ instSrcs i) : cutRead (i :: rest) out a :=
  Or.inl ⟨[],i,rest,rfl,hs,by simp⟩

private theorem transition_hit (u v : Fin 32) (inject : Bool) (n : Mem)
    (bits : Nat → Bool) (i : Inst) (a : Nat) (h : transition u v inject n bits i a = true) :
    (a ≠ instDst i ∧ bits a = true) ∨ (∃ s, s ∈ instSrcs i ∧ bits s = true) ∨
      (inject = true ∧ isMulInst i = true ∧ a = instDst i ∧ component u v n a = true) := by
  by_cases he : a = instDst i
  · right
    cases i with
    | mul d s t =>
      subst a
      exact Or.inr (by simpa [transition, setBit, instDst, isMulInst] using h)
    | copy d s =>
      subst a
      exact Or.inl ⟨s, by simp [instSrcs], by simpa [transition, setBit, instDst] using h⟩
    | add d s t | sub d s t =>
      subst a
      simp only [transition, instDst, setBit, ite_true] at h
      left
      cases hs : bits s
      · exact ⟨t, by simp [instSrcs], by simpa [hs, false_bxor] using h⟩
      · exact ⟨s, by simp [instSrcs], hs⟩
  · exact Or.inl ⟨he, by cases i <;> simp only [instDst] at he <;> simpa [transition, setBit, he] using h⟩

/-- A real multiplication in the suffix, identified by its prefix and by its
    physical destination read before overwrite (or its exit occurrence). -/
def production (u v : Fin 32) (m : Mem) (c : Nat) (post : List Inst)
    (out : Nat) (atAddr : Nat → Prop) : Prop :=
  ∃ pre i rest before cb after ca, post = pre ++ i :: rest ∧
    runOps m c pre = some (before,cb) ∧ stepInst before cb i = some (after,ca) ∧
    isMulInst i = true ∧ component u v after (instDst i) = true ∧
    cutRead rest out (instDst i) ∧ atAddr (instDst i)

private theorem replay_origin (u v : Fin 32) (inject : Bool) (post : List Inst)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (bits : Nat → Bool) (d : Nat) (h : replay u v inject post m bits d = true) :
    (∃ a, bits a = true ∧ cutRead post d a) ∨
      (inject = true ∧ production u v m c post d (fun _ => True)) := by
  induction post generalizing m c bits with
  | nil => exact Or.inl ⟨d,h,Or.inr ⟨rfl, by simp⟩⟩
  | cons i rest ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨n,cn⟩ := state
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      simp only [replay, hs0] at h
      rcases ih hr _ h with ⟨a,ha,read⟩ | ⟨hi,pre,j,tail,b,cb,n',cn',he,hpre,hj,hm,hq,huse,_⟩
      · rcases transition_hit u v inject n bits i a ha with ⟨hne,hbit⟩ | ⟨s,hsrc,hbit⟩ |
          ⟨hi,hm,he,hq⟩
        · exact Or.inl ⟨a,hbit,cutRead_cons hne read⟩
        · exact Or.inl ⟨s,hbit,headRead d hsrc⟩
        · subst a
          exact Or.inr ⟨hi,[],i,rest,m,c,n,cn,rfl,rfl,hs,hm,hq,read,trivial⟩
      · exact Or.inr ⟨hi,i::pre,j,tail,b,cb,n',cn',by simp [he],
          by simpa only [runOps,hs] using hpre,hj,hm,hq,huse,trivial⟩

/-- The cut contribution and the fresh contribution form exclusive parity
    branches. Each branch identifies an actual physical occurrence. -/
theorem retained_or_recomputed (u v : Fin 32) (post : List Inst)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf)) (d : Nat)
    (hout : component u v f d = true) :
    (retained u v m post d = true ∧ recomputed u v m post d = false ∧
      ∃ a, component u v m a = true ∧ cutRead post d a) ∨
    (retained u v m post d = false ∧ recomputed u v m post d = true ∧
      production u v m c post d (fun _ => True)) := by
  have h := (output_split u v post hr d).symm.trans hout
  cases ht : retained u v m post d <;> rw [ht] at h
  · rw [false_bxor] at h
    rcases replay_origin u v true post hr (fun _ => false) d h with ⟨_,bad,_⟩ | ⟨_,hn⟩
    · contradiction
    · exact Or.inr ⟨rfl,h,hn⟩
  · have hf : recomputed u v m post d = false := by
      cases he : recomputed u v m post d
      · rfl
      · rw [he] at h; contradiction
    rcases replay_origin u v false post hr (component u v m) d ht with hn | ⟨bad,_⟩
    · exact Or.inl ⟨rfl,hf,hn⟩
    · contradiction

/-- Immediately after an isolated birth, the retained output contribution
    identifies an observation of that very version. The other parity branch
    identifies a fresh multiplication and the observation of its result. -/
theorem isolated_birth_partition (u v : Fin 32) (post : List Inst)
    {m f : Mem} {c cf scratch out : Nat}
    (hr : runOps m c post = some (f,cf))
    (isolated : ∀ a, component u v m a = true → a = scratch)
    (hout : component u v f out = true) :
    (retained u v m post out = true ∧ recomputed u v m post out = false ∧
      cutRead post out scratch) ∨
    (retained u v m post out = false ∧ recomputed u v m post out = true ∧
      production u v m c post out (fun _ => True)) := by
  rcases retained_or_recomputed u v post hr out hout with
    ⟨hr,hf,a,ha,hu⟩ | fresh
  · exact Or.inl ⟨hr,hf,by simpa only [isolated a ha] using hu⟩
  · exact Or.inr fresh

private theorem muted_substitute (u v : Fin 32) (n : Mem)
    (bits : Nat → Bool) (i : Inst) (targets : List Nat) :
    BackwardQuadraticReads.parity (transition u v false n bits i) targets =
      BackwardQuadraticReads.parity bits (BackwardQuadraticReads.substitute i targets) := by
  induction targets with
  | nil => rfl
  | cons a rest ih =>
    change bxor (transition u v false n bits i a)
      (BackwardQuadraticReads.parity (transition u v false n bits i) rest) =
      BackwardQuadraticReads.parity bits
        ((if a = instDst i then BackwardQuadraticReads.recoveryPorts i else [a]) ++
          BackwardQuadraticReads.substitute i rest)
    rw [ih, BackwardQuadraticReads.parity_append]
    by_cases hit : a = instDst i <;>
      cases i <;> simp_all [transition, setBit, instDst, instSrcs, isMulInst,
        BackwardQuadraticReads.recoveryPorts, BackwardQuadraticReads.parity, bxor_false]

private theorem muted_demand (u v : Fin 32) (post : List Inst) (targets : List Nat)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf)) (bits : Nat → Bool) :
    BackwardQuadraticReads.parity (replay u v false post m bits) targets =
      BackwardQuadraticReads.parity bits (BackwardQuadraticReads.demand post targets) := by
  induction post generalizing m c bits with
  | nil => exact (BackwardQuadraticReads.parity_cancel _ _).symm
  | cons i rest ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨n,cn⟩ := state
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      simp only [replay, hs0, BackwardQuadraticReads.demand]
      rw [ih hr, BackwardQuadraticReads.parity_cancel]
      exact muted_substitute u v n bits i (BackwardQuadraticReads.demand rest targets)

/-- Retained coefficients use the canceled backward demand of the same suffix,
even if several fresh producers contribute and cancel in the output. -/
theorem retained_demand (u v : Fin 32) (post : List Inst) (out : Nat)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf)) :
    retained u v m post out =
      BackwardQuadraticReads.parity (component u v m)
        (BackwardQuadraticReads.demand post [out]) := by
  simpa only [retained, BackwardQuadraticReads.parity, bxor_false] using
    muted_demand u v post [out] hr (component u v m)

/-- If the retained branch is supplied by one isolated expensive address,
the backward demand reaches a nonmultiplication port of that exact cut version. -/
theorem isolated_retained_read (u v : Fin 32) (post : List Inst)
    {m f : Mem} {c cf cap scratch out : Nat}
    (hr : runOps m c post = some (f,cf))
    (isolated : ∀ a, component u v m a = true → a = scratch)
    (ret : retained u v m post out = true) (high : cap < scratch) (cheap : out ≤ cap) :
    ∃ pre i rest, post = pre ++ i :: rest ∧ scratch ∉ pre.map instDst ∧
      instDst i ∈ BackwardQuadraticReads.demand rest [out] ∧
      scratch ∈ BackwardQuadraticReads.recoveryPorts i := by
  have mem : scratch ∈ BackwardQuadraticReads.demand post [out] := by
    apply Classical.byContradiction
    intro absent
    have zero (a) (ha : a ∈ BackwardQuadraticReads.demand post [out]) :
        component u v m a = false := by
      cases h : component u v m a
      · rfl
      · exact False.elim (absent (isolated a h ▸ ha))
    have clear := BackwardQuadraticReads.parity_false_of_zero _ _ zero
    rw [retained_demand u v post out hr, clear] at ret
    contradiction
  rcases BackwardQuadraticReads.demand_cut_read post [out] mem with
    ⟨pre,i,rest,eq,unwritten,demanded,port⟩ | ⟨exit,_⟩
  · exact ⟨pre,i,rest,eq,unwritten,demanded,port⟩
  · have same : scratch = out := List.mem_singleton.mp exit
    omega

end Matmul4x4.Proofs.CoefficientOrigins
