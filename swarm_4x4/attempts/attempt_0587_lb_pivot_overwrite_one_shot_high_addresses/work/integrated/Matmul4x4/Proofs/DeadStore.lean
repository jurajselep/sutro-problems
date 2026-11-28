import Matmul4x4.Proofs.CutwidthM1
import Matmul4x4.Proofs.LoomisWhitney

namespace Matmul4x4.Proofs.DeadStore
open Matmul4x4.Spec Pigeonhole TierDecomp SpaceTime CutwidthM1

/-- A successful step replays the same write on any memory agreeing on its sources. -/
private theorem replay_step {m next m' : Mem} {c k : Nat} (c' : Nat) (i : Inst)
    (run : stepInst m c i = some (next,k))
    (agree : ∀ x ∈ instSrcs i, memGet m' x = memGet m x) :
    ∃ v, next = memSet m (instDst i) v ∧
      stepInst m' c' i = some (memSet m' (instDst i) v,c'+instReadCost i) := by
  have pos := stepInst_srcs_pos run
  cases i with
  | copy d a =>
    obtain ⟨u,hu,eq⟩ := stepInst_copy_inv run
    have hd : ¬d<1 := Nat.not_lt.mpr pos.1
    have ha : ¬a<1 := Nat.not_lt.mpr (pos.2 a (by simp [instSrcs])).1
    have read_a := (agree a (by simp [instSrcs])).trans hu
    exact ⟨u,eq,by simp [stepInst,instDst,instReadCost,hd,ha,read_a]⟩
  | add d a b =>
    obtain ⟨u,v,hu,hv,eq⟩ := stepInst_add_inv run
    have hd : ¬d<1 := Nat.not_lt.mpr pos.1
    have ha : ¬a<1 := Nat.not_lt.mpr (pos.2 a (by simp [instSrcs])).1
    have read_a := (agree a (by simp [instSrcs])).trans hu
    have hb : ¬b<1 := Nat.not_lt.mpr (pos.2 b (by simp [instSrcs])).1
    have read_b := (agree b (by simp [instSrcs])).trans hv
    exact ⟨polyAdd u v,eq,by simp [stepInst,instDst,instReadCost,hd,ha,hb,read_a,read_b,Nat.add_assoc]⟩
  | sub d a b =>
    obtain ⟨u,v,hu,hv,eq⟩ := stepInst_sub_inv run
    have hd : ¬d<1 := Nat.not_lt.mpr pos.1
    have ha : ¬a<1 := Nat.not_lt.mpr (pos.2 a (by simp [instSrcs])).1
    have read_a := (agree a (by simp [instSrcs])).trans hu
    have hb : ¬b<1 := Nat.not_lt.mpr (pos.2 b (by simp [instSrcs])).1
    have read_b := (agree b (by simp [instSrcs])).trans hv
    exact ⟨polySub u v,eq,by simp [stepInst,instDst,instReadCost,hd,ha,hb,read_a,read_b,Nat.add_assoc]⟩
  | mul d a b =>
    obtain ⟨u,v,w,hu,hv,hw,eq⟩ := stepInst_mul_inv run
    have hd : ¬d<1 := Nat.not_lt.mpr pos.1
    have ha : ¬a<1 := Nat.not_lt.mpr (pos.2 a (by simp [instSrcs])).1
    have read_a := (agree a (by simp [instSrcs])).trans hu
    have hb : ¬b<1 := Nat.not_lt.mpr (pos.2 b (by simp [instSrcs])).1
    have read_b := (agree b (by simp [instSrcs])).trans hv
    exact ⟨w,eq,by simp [stepInst,instDst,instReadCost,hd,ha,hb,read_a,read_b,hw,Nat.add_assoc]⟩

private def Agree (xs : List Nat) (m' m : Mem) :=
  ∀ x ∈ xs, memGet m' x = memGet m x

private theorem replay_ops (ops : List Inst) (outs : List Nat) {m next m' : Mem} {c k : Nat}
    (c' : Nat) (run : runOps m c ops = some (next,k)) (agree : Agree (liveAt ops outs) m' m) :
    ∃ f, runOps m' c' ops = some (f,c'+sumList instReadCost ops) ∧ Agree outs f next := by
  induction ops generalizing m m' c c' with
  | nil =>
    obtain ⟨rfl,rfl⟩ := (Prod.mk.inj (Option.some.inj run))
    exact ⟨m',by simp [runOps,sumList],fun x h => agree x (mem_liveAt_nil h)⟩
  | cons i rest ih =>
    unfold runOps at run
    cases h : stepInst m c i with
    | none => simp [h] at run
    | some pair =>
      obtain ⟨after,j⟩ := pair
      simp only [h] at run
      obtain ⟨v,eq,step⟩ := replay_step c' i h (fun x hx => agree x (mem_liveAt_of_src rest outs hx))
      have cont : Agree (liveAt rest outs) (memSet m' (instDst i) v) after := by
        intro x hx
        rw [eq]
        by_cases he : x=instDst i
        · simp [he,memGet_memSet_eq]
        · simpa only [memGet_memSet_ne _ _ he] using agree x (mem_liveAt_of_ne_dst rest outs hx he)
      obtain ⟨f,hr,eqf⟩ := ih (c'+instReadCost i) run cont
      exact ⟨f,by simpa [runOps,step,sumList_cons,Nat.add_assoc] using hr,eqf⟩

private theorem replay_outputs (outs : List Nat) {m m' : Mem} {c k : Nat} (c' : Nat)
    {vs : List Poly} (run : collectOutputs m c outs = some (vs,k)) (agree : Agree outs m' m) :
    collectOutputs m' c' outs = some (vs,c'+sumList addrCost outs) := by
  induction outs generalizing vs c c' k with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
    simp [collectOutputs,sumList]
  | cons a xs ih =>
    simp only [collectOutputs] at run ⊢
    split at run
    · contradiction
    rename_i ha
    simp only [ite_eq_right ha]
    cases hv : memGet m a with
    | none => simp [hv] at run
    | some v =>
      cases hrest : collectOutputs m (c+addrCost a) xs with
      | none => simp [hv,hrest] at run
      | some pair =>
        obtain ⟨ys,j⟩ := pair
        simp only [hv,hrest,Option.some.injEq,Prod.mk.injEq] at run
        rw [(agree a (by simp)).trans hv, ih (c'+addrCost a) hrest
          (fun x hx => agree x (List.mem_cons_of_mem _ hx))]
        simp [←run.1,sumList_cons,Nat.add_assoc]

private theorem join_run (pre tail : List Inst) {m mid f : Mem} {c j k : Nat}
    (left : runOps m c pre = some (mid,j)) (right : runOps mid j tail = some (f,k)) :
    runOps m c (pre++tail) = some (f,k) := by
  induction pre generalizing m c with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj left)
    exact right
  | cons i rest ih =>
    simp only [runOps,List.cons_append] at left ⊢
    cases hs : stepInst m c i with
    | none => simp [hs] at left
    | some pair =>
      obtain ⟨m',c'⟩ := pair
      simp only [hs] at left ⊢
      exact ih left

/-- Removing a store whose value is never observed before replacement
preserves the entire list of symbolic outputs and saves its read cost. -/
theorem erase_dead (p : Program) (hv : ValidMatmul4x4 p) (pre tail : List Inst) (i : Inst)
    (cut : p.ops=pre++i::tail) (dead : instDst i ∉ liveAt tail p.outputs) :
    let q := {p with ops := pre++tail}
    ValidMatmul4x4 q ∧ q.cost + instReadCost i = p.cost := by
  let q := {p with ops := pre++tail}
  obtain ⟨_,_,_,final,k,run,col⟩ := unpack_valid p hv
  rw [cut] at run
  obtain ⟨m,c,prefixRun,rest⟩ := LoomisWhitney.runOps_append pre _ run
  unfold runOps at rest
  cases hs : stepInst m c i with
  | none => simp [hs] at rest
  | some pair =>
    obtain ⟨after,j⟩ := pair
    simp only [hs] at rest
    obtain ⟨m',prefixReplay,ag⟩ := replay_ops pre (liveAt tail p.outputs) 0 prefixRun
      (m':=p.inputs.zip (symbolicInputs 4)) (fun _ _ => rfl)
    have ag' : Agree (liveAt tail p.outputs) m' after := by
      intro x hx
      have distinct : x ≠ instDst i := fun eq => dead (eq ▸ hx)
      exact (ag x hx).trans (stepInst_other_eq hs distinct).symm
    obtain ⟨f,replay,agf⟩ := replay_ops tail p.outputs (0 + sumList instReadCost pre) rest ag'
    have run' := join_run pre tail prefixReplay replay
    have out := replay_outputs p.outputs (0 + sumList instReadCost pre + sumList instReadCost tail) col agf
    have static : q.cost = (0 + sumList instReadCost pre + sumList instReadCost tail) +
        sumList addrCost p.outputs := by
      simp [q,Program.cost,foldl_add_eq_sumList]
    have pcost : q.cost+instReadCost i=p.cost := by
      simp only [q,Program.cost,foldl_add_eq_sumList,cut,sumList_append,sumList_cons]
      omega
    refine ⟨?_,pcost⟩
    change ValidMatmul4x4 q
    by_cases len : (p.inputs.length != (symbolicInputs 4).length) = true
    · simp [ValidMatmul4x4,scoreMatmul,simulate,len] at hv
    by_cases pos : (!(p.inputs.all (· ≥ 1))) = true
    · simp [ValidMatmul4x4,scoreMatmul,simulate,len,pos] at hv
    by_cases dist : (!(allDistinct p.inputs)) = true
    · simp [ValidMatmul4x4,scoreMatmul,simulate,len,pos,dist] at hv
    unfold ValidMatmul4x4 scoreMatmul simulate
    change (match (if p.inputs.length != (symbolicInputs 4).length then none else if !(p.inputs.all (· ≥ 1)) then none else if !(allDistinct p.inputs) then none else
      match runOps (p.inputs.zip (symbolicInputs 4)) 0 (pre++tail) with
      | none => none
      | some (mem,cost) => collectOutputs mem cost p.outputs) with
      | none => none
      | some (vs,cost) => if vs == expectedMatmulOutputs 4 then some cost else none) = some q.cost
    simp only [ite_eq_right len,ite_eq_right pos,ite_eq_right dist,run']
    rw [out,static]
    simp

end Matmul4x4.Proofs.DeadStore
