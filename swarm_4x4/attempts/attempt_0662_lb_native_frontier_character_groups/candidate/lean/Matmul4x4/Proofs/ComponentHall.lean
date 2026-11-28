import Matmul4x4.Proofs.CheapScan

namespace Matmul4x4.Proofs.ComponentHall

open Matmul4x4.Spec Algebra Pigeonhole FourUse CopyCharge

/-- Sum of two coordinate contractions over the binary field. -/
def contract (q : QuadForm) (u v : Fin 32) : LinVec :=
  vAdd (iota q u) (iota q v)

def readsPair (u v : Fin 32) (w : LinVec × LinVec) : Bool :=
  bxor (w.1 u) (w.1 v) || bxor (w.2 u) (w.2 v)

private theorem contract_zero (u v : Fin 32) : contract qZero u v = vZero := rfl

private theorem contract_add (x y : QuadForm) (u v : Fin 32) :
    contract (qAdd x y) u v = vAdd (contract x u v) (contract y u v) := by
  funext j
  change bxor (bxor (x u j) (y u j)) (bxor (x v j) (y v j)) =
    bxor (bxor (x u j) (x v j)) (bxor (y u j) (y v j))
  cases x u j <;> cases y u j <;> cases x v j <;> cases y v j <;> rfl

private theorem contract_wedge_zero (u v : Fin 32) (w : LinVec × LinVec)
    (h : readsPair u v w = false) : contract (wedge w.1 w.2) u v = vZero := by
  rcases w with ⟨a,b⟩
  have ⟨ha,hb⟩ := Bool.or_eq_false_iff.mp h
  change bxor (a u) (a v) = false at ha
  change bxor (b u) (b v) = false at hb
  have ea : a u = a v := by
    cases h₁ : a u <;> cases h₂ : a v <;> simp [h₁,h₂,bxor] at ha ⊢
  have eb : b u = b v := by
    cases h₁ : b u <;> cases h₂ : b v <;> simp [h₁,h₂,bxor] at hb ⊢
  unfold contract
  rw [iota_wedge, iota_wedge]
  simp only [ea, eb]
  funext j
  exact bxor_self _

private def contracted (u v : Fin 32) (ws : List (LinVec × LinVec)) : List LinVec :=
  (ws.filter (readsPair u v)).map (fun w => contract (wedge w.1 w.2) u v)

private theorem comb_span (u v : Fin 32) (ws : List (LinVec × LinVec)) (mask : Nat) :
    InSpan linXorMod (contracted u v ws)
      (contract (comb quadXorMod (ws.map (fun w => wedge w.1 w.2)) mask) u v) := by
  induction ws generalizing mask with
  | nil => exact inSpan_zero linXorMod []
  | cons w ws ih =>
    let g := contract (wedge w.1 w.2) u v
    have tail := ih (mask / 2)
    by_cases h : readsPair u v w = true
    · rw [show contracted u v (w :: ws) = g :: contracted u v ws by simp [contracted,h,g]]
      have tail' := inSpan_mono linXorMod _ (fun x hx => inSpan_mem linXorMod _
        (List.mem_cons_of_mem g hx)) tail
      simp only [List.map_cons, comb]
      split
      · rw [show quadXorMod.add = qAdd from rfl, contract_add]
        exact inSpan_add linXorMod _ (inSpan_mem linXorMod _ (List.Mem.head _)) tail'
      · exact tail'
    · have hf := Bool.eq_false_iff.mpr h
      rw [show contracted u v (w :: ws) = contracted u v ws by simp [contracted,hf]]
      simp only [List.map_cons, comb]
      split
      · rw [show quadXorMod.add = qAdd from rfl, contract_add,
          contract_wedge_zero u v w hf, show vAdd vZero _ = _ from linXorMod.zero_add _]
        exact tail
      · exact tail

def sliceOutput (u : Fin 32) (s : Fin 4) : QuadForm :=
  if _ : u.val < 16 then cOut ⟨u.val / 4, by omega⟩ s
  else cOut s ⟨(u.val - 16) % 4, by omega⟩

private theorem pair_pivots :
    (finList 32).all (fun u =>
      (finList 32).all (fun v => (u == v) ||
        (finList 4).all (fun s =>
          (finList 4).all (fun t =>
            eval4 u t.val (contract (sliceOutput u s) u v) == (s.val == t.val))))) = true := by
  decide

/-- The sum of two distinct coordinate functionals gives four independent
target vectors. Each incident product occurrence supplies at most one. -/
theorem pair_ge_four (u v : Fin 32) (hne : u ≠ v) (ws : List (LinVec × LinVec))
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) :
    4 ≤ (ws.filter (readsPair u v)).length := by
  let targets := (finList 4).map (fun s => contract (sliceOutput u s) u v)
  have hlen : targets.length = 4 := by simp [targets,length_finList]
  have hmem : ∀ x ∈ targets, InSpan linXorMod (contracted u v ws) x := by
    intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    have hs : InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (sliceOutput u s) := by
      unfold sliceOutput
      split <;> apply hspan
    obtain ⟨mask, _, hmask⟩ := hs
    rw [← hmask]
    exact comb_span u v ws mask
  have pivot (s t : Nat) (hs : s < targets.length) (ht : t < targets.length) :
      eval4 u t (nthDef vZero targets s) = (s == t) := by
    rw [hlen] at hs ht
    let fs : Fin 4 := ⟨s,hs⟩
    let ft : Fin 4 := ⟨t,ht⟩
    have hp := forall_fin_of_all _ (forall_fin_of_all _ pair_pivots u) v
    rw [beq_false_of_ne' hne, Bool.false_or] at hp
    have hh := eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _ hp fs) ft)
    change eval4 u t (nthDef vZero targets fs.val) = (s == t)
    rw [show nthDef vZero targets fs.val = _ from nthDef_finList_map _ _ fs]
    exact hh
  have h := pivots_le_length linXorMod (contracted u v ws) targets (eval4 u)
    (eval4_zero u) (eval4_add u) pivot hmem
  simpa [hlen, contracted] using h

theorem program_pair_ge_four (p : Program) (hv : ValidMatmul4x4 p) (u v : Fin 32)
    (hne : u ≠ v) :
    4 ≤ ((collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4))
      p.ops p.outputs).filter (readsPair u v)).length := by
  obtain ⟨_, _, _, _, _, hr, hc⟩ := TierDecomp.unpack_valid p hv
  exact pair_ge_four u v hne _ (ExactProducts.spans_outputs p hr hc)


abbrev ProductOperands := LinVec × LinVec

def operandUses (ws : List ProductOperands) : List LinVec :=
  ws.flatMap fun w => [w.1,w.2]

private def count (xs : List α) (p : α → Bool) : Nat := (xs.filter p).length

private theorem singleton_count (s : Fin 32) (ws : List ProductOperands) :
    count ws (hasU s) ≤ count (operandUses ws) (fun w => w s) := by
  induction ws with
  | nil => simp [count, operandUses]
  | cons w ws ih =>
    rcases w with ⟨a,b⟩
    cases ha : a s <;> cases hb : b s <;>
      simp [count, operandUses, hasU, ha, hb] at ih ⊢ <;> omega

private theorem pair_count (u v : Fin 32) (ws : List ProductOperands) :
    count ws (hasU u) + count ws (hasU v) + count ws (readsPair u v) ≤
      2 * count (operandUses ws) (fun w => w u || w v) := by
  induction ws with
  | nil => simp [count, operandUses]
  | cons w ws ih =>
    rcases w with ⟨a,b⟩
    cases hau : a u <;> cases hav : a v <;> cases hbu : b u <;> cases hbv : b v <;>
      simp [count, operandUses, hasU, readsPair, hau, hav, hbu, hbv, bxor] at ih ⊢ <;> omega

/-- Four distinct operand occurrences are required for an isolated coordinate. -/
theorem singleton_slots (s : Fin 32) (ws : List ProductOperands)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) :
    4 ≤ ((operandUses ws).filter (fun w => w s)).length :=
  Nat.le_trans (wedges_filter_hasU_ge_4 s ws hspan) (singleton_count s ws)

/-- Pooling both coordinates and their sum requires six physical operand
occurrences. A single operand is counted at most twice by the three cuts. -/
theorem pair_slots (u v : Fin 32) (hne : u ≠ v) (ws : List ProductOperands)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) :
    6 ≤ ((operandUses ws).filter (fun w => w u || w v)).length := by
  have hu := wedges_filter_hasU_ge_4 u ws hspan
  have hv := wedges_filter_hasU_ge_4 v ws hspan
  have huv := pair_ge_four u v hne ws hspan
  have hp := pair_count u v ws
  unfold count at hp
  omega

theorem program_pair_slots (p : Program) (hv : ValidMatmul4x4 p) (u v : Fin 32)
    (hne : u ≠ v) :
    6 ≤ ((operandUses (collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4))
      p.ops p.outputs)).filter (fun w => w u || w v)).length := by
  obtain ⟨_, _, _, _, _, hr, hc⟩ := TierDecomp.unpack_valid p hv
  exact pair_slots u v hne _ (ExactProducts.spans_outputs p hr hc)


/-- Disjoint component labels reserve disjoint operand occurrences. The sum
of the local Hall demands is therefore bounded by the physical slot count. -/
theorem pooled_slots (component : LinVec → Nat) (demand : Nat → Nat)
    (labels : List Nat) (slots : List LinVec) (distinct : labels.Nodup)
    (localBound : ∀ label ∈ labels,
      demand label ≤ (slots.filter fun slot => component slot == label).length) :
    (labels.map demand).sum ≤ slots.length := by
  induction labels generalizing slots with
  | nil => simp
  | cons k ks ih =>
    let yes := fun w => component w == k
    let no := fun w => !(yes w)
    have part := filter_partition_length yes no slots (fun _ _ => rfl)
    have head := localBound k (List.Mem.head _)
    have tail : (ks.map demand).sum ≤ (slots.filter no).length := by
      apply ih (slots.filter no) (List.nodup_cons.mp distinct).2
      intro j hj
      have diff : k ≠ j := fun eq => (List.nodup_cons.mp distinct).1 (eq ▸ hj)
      have eq : ((slots.filter no).filter (fun w => component w == j)) =
          slots.filter (fun w => component w == j) := by
        rw [List.filter_filter]
        congr 1
        funext w
        by_cases h : component w = j
        · simp [no,yes,h,Ne.symm diff]
        · simp [h]
      rw [eq]
      exact localBound j (List.Mem.tail _ hj)
    simp only [List.map_cons, List.sum_cons]
    change demand k ≤ (slots.filter yes).length at head
    omega

theorem operandUses_length (ws : List ProductOperands) :
    (operandUses ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [operandUses] at ih ⊢; omega

end Matmul4x4.Proofs.ComponentHall
