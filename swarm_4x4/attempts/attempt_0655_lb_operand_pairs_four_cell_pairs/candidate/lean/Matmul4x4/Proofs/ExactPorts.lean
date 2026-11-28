import Matmul4x4.Proofs.ComponentHall
import Matmul4x4.Proofs.RankLossGates

namespace Matmul4x4.Proofs.ExactPorts
open Classical Matmul4x4.Spec Algebra Pigeonhole FourUse ComponentHall DependencyPaths

structure Test where
  eval : LinVec → Bool
  zero : eval vZero = false
  add : ∀ x y, eval (vAdd x y) = bxor (eval x) (eval y)

def Test.sum (a b : Test) : Test where
  eval v := bxor (a.eval v) (b.eval v)
  zero := by simp [a.zero,b.zero,bxor]
  add x y := by
    rw [a.add,b.add]
    cases a.eval x <;> cases a.eval y <;> cases b.eval x <;> cases b.eval y <;> rfl

def Test.coord (u : Fin 32) : Test := ⟨fun v => v u, rfl, fun _ _ => rfl⟩

private def observed (t : Test) (coord : Fin 4 → Fin 32) (q : QuadForm) : LinVec :=
  fun x => if h : x.val < 4 then t.eval (iota q (coord ⟨x.val,h⟩)) else false

private theorem obs_zero (t : Test) (coord : Fin 4 → Fin 32) :
    observed t coord qZero = vZero := by
  funext x
  by_cases h : x.val < 4 <;> simp [observed,h,vZero,t.zero,show ∀ a, iota qZero a = vZero from fun _ => rfl]

private theorem obs_add (t : Test) (coord : Fin 4 → Fin 32) (q r : QuadForm) :
    observed t coord (qAdd q r) = vAdd (observed t coord q) (observed t coord r) := by
  funext x
  by_cases h : x.val < 4 <;> simp [observed,h,vAdd,bxor,t.add,
    show ∀ a, iota (qAdd q r) a = vAdd (iota q a) (iota r a) from fun _ => rfl]

private def active (t : Test) (w : ProductOperands) := t.eval w.1 || t.eval w.2

private theorem obs_inactive (t : Test) (coord : Fin 4 → Fin 32)
    (w : ProductOperands) (h : active t w = false) :
    observed t coord (wedge w.1 w.2) = vZero := by
  have ⟨ha,hb⟩ := Bool.or_eq_false_iff.mp h
  funext x
  by_cases hx : x.val < 4
  · simp only [observed,hx,dite_true,vZero]
    rw [iota_wedge,t.add]
    have scaled (a : Bool) (v : LinVec) (hv : t.eval v = false) :
        t.eval (vScale a v) = false := by
      cases a
      · exact t.zero
      · exact hv
    rw [scaled _ _ ha, scaled _ _ hb]
    rfl
  · simp [observed,hx,vZero]

private theorem obs_span (t : Test) (coord : Fin 4 → Fin 32) (ws : List ProductOperands)
    (mask : Nat) :
    InSpan linXorMod ((ws.filter (active t)).map (fun w => observed t coord (wedge w.1 w.2)))
      (observed t coord (comb quadXorMod (ws.map (fun w => wedge w.1 w.2)) mask)) := by
  induction ws generalizing mask with
  | nil => rw [List.map_nil,comb,show quadXorMod.zero = qZero from rfl,obs_zero]; exact inSpan_zero _ _
  | cons w ws ih =>
    have tail := ih (mask / 2)
    by_cases h : active t w = true
    · simp only [List.filter_cons,h,ite_true,List.map_cons]
      have tail' := inSpan_mono linXorMod _ (fun _ hm => inSpan_mem linXorMod _ (List.mem_cons_of_mem (observed t coord (wedge w.1 w.2)) hm)) tail
      simp only [comb]
      split
      · rw [show quadXorMod.add = qAdd from rfl,obs_add]
        exact inSpan_add _ _ (inSpan_mem _ _ (List.mem_cons_self)) tail'
      · exact tail'
    · simp only [List.filter_cons,Bool.eq_false_iff.mpr h,Bool.false_eq_true,ite_false,List.map_cons,comb]
      split
      · rw [show quadXorMod.add = qAdd from rfl,obs_add,obs_inactive _ _ _ (Bool.eq_false_iff.mpr h),
          show vAdd vZero _ = _ from linXorMod.zero_add _]
        exact tail
      · exact tail

private theorem ports_ge_active (t : Test) (ws : List ProductOperands) :
    (ws.filter (active t)).length ≤ ((operandUses ws).filter t.eval).length := by
  induction ws with
  | nil => simp [operandUses]
  | cons w ws ih =>
    rcases w with ⟨a,b⟩
    cases ha : t.eval a <;> cases hb : t.eval b <;>
      simp [active,operandUses,ha,hb] at ih ⊢ <;> omega

theorem four_ports (t : Test) (hne : ∃ x : Fin 32, t.eval (unitVec x) = true)
    (ws : List ProductOperands)
    (span : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j)) :
    4 ≤ ((operandUses ws).filter t.eval).length := by
  obtain ⟨row,col,coord,piv⟩ := four_contracted_outputs t.eval t.zero hne
  let target (s : Fin 4) := observed t coord (cOut (row s) (col s))
  let targets := (finList 4).map target
  let gs := (ws.filter (active t)).map (fun w => observed t coord (wedge w.1 w.2))
  have len : targets.length = 4 := by simp [targets,length_finList]
  have hm : ∀ v ∈ targets, InSpan linXorMod gs v := by
    intro v hv
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨mask,_,he⟩ := span (row s) (col s)
    unfold target
    rw [← he]
    exact obs_span t coord ws mask
  have hd := pivots_le_length linXorMod gs targets
    (fun j v => if h : j < 32 then v ⟨j,h⟩ else false)
    (by intro j; by_cases h : j < 32 <;> simp [h,linXorMod,vZero])
    (by intro j x y; by_cases h : j < 32 <;> simp [h,linXorMod,vAdd,bxor])
    (by
      intro i j hi hj
      rw [len] at hi hj
      have h32 : j < 32 := by omega
      simp only [h32,dite_true]
      rw [show nthDef linXorMod.zero targets i = target ⟨i,hi⟩ from nthDef_finList_map _ _ ⟨i,hi⟩]
      have eq : ((⟨i,hi⟩ : Fin 4) == ⟨j,hj⟩) = (i == j) := rfl
      simpa [target,observed,hj,eq] using piv ⟨i,hi⟩ ⟨j,hj⟩) hm
  simpa [len,gs] using Nat.le_trans hd (by simpa [gs] using ports_ge_active t ws)


private theorem sum_weights (a b : Test) (ps : List LinVec) :
    (ps.filter a.eval).length + (ps.filter b.eval).length +
      (ps.filter (a.sum b).eval).length ≤ 2*ps.length := by
  induction ps with
  | nil => simp
  | cons v vs ih =>
    cases ha : a.eval v <;> cases hb : b.eval v <;>
      simp only [List.filter_cons,List.length_cons,ha,hb,ite_true,Bool.false_eq_true,ite_false]
      <;> simp only [show (a.sum b).eval v = bxor (a.eval v) (b.eval v) from rfl,ha,hb,bxor,ite_true,Bool.false_eq_true,ite_false,List.length_cons] <;> omega

/-- Shorten on a port by eliminating one basis test. The other tests
retain their diagonal unit witnesses. -/
private theorem shortened (ps : List LinVec) (units : List (Fin 32)) (ts : Fin 32 → Test)
    (nd : units.Nodup) (many : 2 ≤ units.length)
    (piv : ∀ i ∈ units, ∀ j ∈ units, (ts i).eval (unitVec j) = (i == j))
    (weight : ∀ t : Test, (∃ j : Fin 32, t.eval (unitVec j) = true) →
      (∀ v, (∀ i ∈ units, (ts i).eval v = false) → t.eval v = false) →
      4 ≤ (ps.filter t.eval).length) :
    units.length + 4 ≤ ps.length := by
  classical
  induction ps generalizing units ts with
  | nil =>
    obtain ⟨i,is,rfl⟩ : ∃ i is, units = i :: is := by
      cases units with
      | nil => simp at many
      | cons i is => exact ⟨i,is,rfl⟩
    have hi : i ∈ i :: is := List.mem_cons_self
    have w := weight (ts i) ⟨i,by simpa using piv i hi i hi⟩ (fun v h => h i hi)
    simp at w
  | cons v vs ih =>
    by_cases two : units.length = 2
    · obtain ⟨i,j,rfl⟩ : ∃ i j, units = [i,j] := by
        cases units with
        | nil => simp at two
        | cons i is =>
          cases is with
          | nil => simp at two
          | cons j js =>
            have e : js = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at two; omega)
            exact ⟨i,j,by rw [e]⟩
      have hi : i ∈ [i,j] := by simp
      have hj : j ∈ [i,j] := by simp
      have ne : j ≠ i := by simpa [eq_comm] using nd
      have a := weight (ts i) ⟨i,by simpa using piv i hi i hi⟩ (fun w h => h i hi)
      have b := weight (ts j) ⟨j,by simpa using piv j hj j hj⟩ (fun w h => h j hj)
      have c := weight ((ts i).sum (ts j))
        ⟨i,by simp [Test.sum,piv i hi i hi,piv j hj i hi,beq_false_of_ne ne,bxor]⟩
        (fun w h => by simp [Test.sum,h i hi,h j hj,bxor])
      have total := sum_weights (ts i) (ts j) (v::vs)
      simp only [List.length_cons,List.length_nil] at total ⊢
      omega
    · by_cases hit : ∃ i ∈ units, (ts i).eval v = true
      · obtain ⟨i,hi,he⟩ := hit
        let rest := units.erase i
        let next (j : Fin 32) := if (ts j).eval v then (ts j).sum (ts i) else ts j
        have len : rest.length + 1 = units.length := by
          simp only [rest,List.length_erase_of_mem hi]
          omega
        have hn (j) (hj : j ∈ rest) : j ≠ i :=
          fun e => List.Nodup.not_mem_erase nd (e ▸ hj)
        have sub (j) (hj : j ∈ rest) : j ∈ units := List.mem_of_mem_erase hj
        have erase0 (j) : (next j).eval v = false := by
          cases h : (ts j).eval v <;> simp [next,h,Test.sum,he,bxor]
        have tail := ih rest next (nd.erase i) (by omega)
          (by
            intro j hj k hk
            have ik : (i == k) = false := beq_false_of_ne (Ne.symm (hn k hk))
            have h0 : (ts i).eval (unitVec k) = false := (piv i hi k (sub k hk)).trans ik
            cases h : (ts j).eval v <;> simp [next,h,Test.sum,h0,piv j (sub j hj) k (sub k hk),bxor_false])
          (by
            intro t ht hzero
            have nt := weight t ht (fun w hw => hzero w (fun j hj => by
              cases hjv : (ts j).eval v <;> simp [next,hjv,Test.sum,hw j (sub j hj),hw i hi,bxor]))
            have hv := hzero v (fun j _ => erase0 j)
            simpa [hv] using nt)
        simp only [List.length_cons]
        omega
      · have tail := ih units ts nd many piv (by
          intro t ht hz
          have he : t.eval v = false := hz v (fun j hj => Bool.eq_false_iff.mpr (fun h => hit ⟨j,hj,h⟩))
          simpa [he] using weight t ht hz)
        simp only [List.length_cons]
        omega

theorem class_slots (units : List (Fin 32)) (nd : units.Nodup)
    (ws : List ProductOperands)
    (span : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (pick : LinVec → Bool)
    (covers : ∀ v ∈ operandUses ws, ∀ j ∈ units, v j = true → pick v = true) :
    (if units.length = 0 then 0 else units.length + 4 - (if units.length = 1 then 1 else 0)) ≤
      ((operandUses ws).filter pick).length := by
  by_cases empty : units.length = 0
  · simp [empty]
  have weight (t : Test) (ht : ∃ j : Fin 32, t.eval (unitVec j) = true)
      (hz : ∀ v, (∀ i ∈ units, v i = false) → t.eval v = false) :
      4 ≤ (((operandUses ws).filter pick).filter t.eval).length := by
    have he : ((operandUses ws).filter pick).filter t.eval = (operandUses ws).filter t.eval := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro v hv
      by_cases h : t.eval v = true
      · have hp : pick v = true := by
          apply Classical.byContradiction
          intro no
          have zero := hz v fun j hj => Bool.eq_false_iff.mpr (fun hh => no (covers v hv j hj hh))
          simp [h] at zero
        simp [h,hp]
      · simp [Bool.eq_false_iff.mpr h]
    rw [he]
    exact four_ports t ht ws span
  by_cases one : units.length = 1
  · obtain ⟨i,is,he⟩ : ∃ i is, units = i::is := by
      cases units with
      | nil => simp at one
      | cons i is => exact ⟨i,is,rfl⟩
    have hi : i ∈ units := he ▸ List.mem_cons_self
    have w := weight (Test.coord i) ⟨i,by simp [Test.coord,unitVec]⟩ (fun v hv => hv i hi)
    simpa [empty,one] using Nat.le_trans w (List.length_filter_le _ _)
  · have w := shortened ((operandUses ws).filter pick) units Test.coord nd (by omega)
      (by intro i _ j _; rfl) weight
    simpa [empty,one] using w

#print axioms class_slots
end Matmul4x4.Proofs.ExactPorts
