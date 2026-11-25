import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.TierDecomp

namespace Matmul4x4.Proofs.ExitAndInputs

open Matmul4x4.Spec
open Matmul4x4.Proofs.TierDecomp

/-!
  Part 1: Memory Lookup / Update Characterization (`memGet`, `memSet`)
-/

theorem bool_and_eq_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h <;> exact ⟨rfl, rfl⟩

theorem bool_or_eq_false {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b <;> cases h <;> exact ⟨rfl, rfl⟩

theorem bool_or_of_both_false {a b : Bool} (ha : a = false) (hb : b = false) : (a || b) = false := by
  rw [ha, hb]
  rfl

theorem bool_or_true_right (b : Bool) : (b || true) = true := by
  cases b <;> rfl

theorem bool_or_true_mid (a c : Bool) : ((a || true) || c) = true := by
  cases a <;> rfl

theorem nat_bne_false_eq (a b : Nat) (h : (a != b) = false) : a = b := by
  have ⟨b0, hab⟩ : ∃ b0, (a == b) = b0 := ⟨_, rfl⟩
  change (!(a == b)) = false at h
  rw [hab] at h
  cases b0 with
  | false => cases h
  | true => exact (nat_beq_iff a b).mp hab

theorem memGet_cons (k : Nat) (v : Poly) (rest : Mem) (a : Nat) :
    memGet ((k, v) :: rest) a = if k == a then some v else memGet rest a := by
  have ⟨b0, h⟩ : ∃ b0, (k == a) = b0 := ⟨_, rfl⟩
  rw [h]
  cases b0 with
  | false =>
    have hf : (((k, v) :: rest : Mem).find? (fun kv => kv.1 == a)) =
        (rest.find? (fun kv => kv.1 == a)) := by
      simp [List.find?, h]
    unfold memGet
    rw [hf]
    rfl
  | true =>
    have hf : (((k, v) :: rest : Mem).find? (fun kv => kv.1 == a)) = some (k, v) := by
      simp [List.find?, h]
    unfold memGet
    rw [hf]
    rfl

theorem memGet_filter_ne (dst a : Nat) (hne : (dst == a) = false) :
    (mem : Mem) → memGet (mem.filter (fun kv => kv.1 != dst)) a = memGet mem a
  | [] => rfl
  | (k, v) :: rest => by
    have ⟨b0, hk⟩ : ∃ b0, (k != dst) = b0 := ⟨_, rfl⟩
    cases b0 with
    | false =>
      have hfilt : (((k, v) :: rest : Mem).filter (fun kv => kv.1 != dst)) =
          (rest.filter (fun kv => kv.1 != dst)) := by
        simp [List.filter, hk]
      have hkd : k = dst := nat_bne_false_eq k dst hk
      rw [hfilt, memGet_cons, hkd, hne]
      exact memGet_filter_ne dst a hne rest
    | true =>
      have hfilt : (((k, v) :: rest : Mem).filter (fun kv => kv.1 != dst)) =
          (k, v) :: (rest.filter (fun kv => kv.1 != dst)) := by
        simp [List.filter, hk]
      rw [hfilt, memGet_cons, memGet_cons, memGet_filter_ne dst a hne rest]

theorem memGet_memSet (mem : Mem) (dst : Nat) (v : Poly) (a : Nat) :
    memGet (memSet mem dst v) a = if dst == a then some v else memGet mem a := by
  unfold memSet
  rw [memGet_cons]
  have ⟨b0, h⟩ : ∃ b0, (dst == a) = b0 := ⟨_, rfl⟩
  rw [h]
  cases b0 with
  | false => exact memGet_filter_ne dst a h mem
  | true => rfl

/-!
  Part 2: Polynomial Distinctness & Exit Output Read Cost (`exitCost ≥ 50`)
-/

def MemPoly (p : Poly) : List Poly → Prop
  | [] => False
  | q :: qs => p = q ∨ MemPoly p qs

def notMemPoly (p : Poly) : List Poly → Bool
  | [] => true
  | q :: qs => if p = q then false else notMemPoly p qs

def allDistinctPolys : List Poly → Bool
  | [] => true
  | p :: ps => notMemPoly p ps && allDistinctPolys ps

theorem notMemPoly_ne (p : Poly) :
    (qs : List Poly) → notMemPoly p qs = true → ∀ q, MemPoly q qs → p ≠ q
  | [], _, _, hmem => False.elim hmem
  | r :: rs, hnot, q, hmem => by
    unfold notMemPoly at hnot
    split at hnot
    · cases hnot
    · next hpr =>
      cases hmem with
      | inl hqr => intro hpq; exact hpr (Eq.trans hpq hqr)
      | inr hin => exact notMemPoly_ne p rs hnot q hin

theorem collectOutputs_len_pos (mem : Mem) :
    (outs : List Nat) → (cost : Nat) → (actual : List Poly) → (finalCost : Nat) →
    collectOutputs mem cost outs = some (actual, finalCost) →
    outs.length = actual.length ∧ AllGe 1 outs
  | [], _, actual, finalCost, h => by
    unfold collectOutputs at h
    cases h
    exact ⟨rfl, True.intro⟩
  | a :: rest, cost, actual, finalCost, h => by
    unfold collectOutputs at h
    split at h
    · cases h
    · next ha =>
      have ⟨om, hm⟩ : ∃ om, memGet mem a = om := ⟨_, rfl⟩
      have ⟨oc, hc⟩ : ∃ oc, collectOutputs mem (cost + addrCost a) rest = oc := ⟨_, rfl⟩
      rw [hm, hc] at h
      cases om with
      | none =>
        cases oc <;> cases h
      | some v =>
        cases oc with
        | none => cases h
        | some pair =>
          cases pair with
          | mk vs fc =>
            cases h
            have ⟨hlen, hge⟩ := collectOutputs_len_pos mem rest (cost + addrCost a) vs _ hc
            exact ⟨(by simp only [List.length]; omega), ⟨(by omega), hge⟩⟩

theorem collectOutputs_mem_fwd (mem : Mem) :
    (outs : List Nat) → (cost : Nat) → (actual : List Poly) → (finalCost : Nat) →
    collectOutputs mem cost outs = some (actual, finalCost) →
    ∀ b, MemNat b outs → ∃ q, memGet mem b = some q ∧ MemPoly q actual
  | [], _, _, _, _, _, hmem => False.elim hmem
  | a :: rest, cost, actual, finalCost, h, b, hmem => by
    unfold collectOutputs at h
    split at h
    · cases h
    · have ⟨om, hm⟩ : ∃ om, memGet mem a = om := ⟨_, rfl⟩
      have ⟨oc, hc⟩ : ∃ oc, collectOutputs mem (cost + addrCost a) rest = oc := ⟨_, rfl⟩
      rw [hm, hc] at h
      cases om with
      | none =>
        cases oc <;> cases h
      | some v =>
        cases oc with
        | none => cases h
        | some pair =>
          cases pair with
          | mk vs fc =>
            cases h
            cases hmem with
            | inl hba =>
              rw [hba]
              exact ⟨v, hm, Or.inl rfl⟩
            | inr hin =>
              obtain ⟨q, hqget, hqmem⟩ :=
                collectOutputs_mem_fwd mem rest (cost + addrCost a) vs _ hc b hin
              exact ⟨q, hqget, Or.inr hqmem⟩

theorem collectOutputs_mem_bwd (mem : Mem) :
    (outs : List Nat) → (cost : Nat) → (actual : List Poly) → (finalCost : Nat) →
    collectOutputs mem cost outs = some (actual, finalCost) →
    ∀ q, MemPoly q actual → ∃ b, MemNat b outs ∧ memGet mem b = some q
  | [], _, actual, finalCost, h, q, hq => by
    unfold collectOutputs at h
    cases h
    exact False.elim hq
  | a :: rest, cost, actual, finalCost, h, q, hq => by
    unfold collectOutputs at h
    split at h
    · cases h
    · have ⟨om, hm⟩ : ∃ om, memGet mem a = om := ⟨_, rfl⟩
      have ⟨oc, hc⟩ : ∃ oc, collectOutputs mem (cost + addrCost a) rest = oc := ⟨_, rfl⟩
      rw [hm, hc] at h
      cases om with
      | none =>
        cases oc <;> cases h
      | some v =>
        cases oc with
        | none => cases h
        | some pair =>
          cases pair with
          | mk vs fc =>
            cases h
            cases hq with
            | inl hqv =>
              rw [hqv]
              exact ⟨a, Or.inl rfl, hm⟩
            | inr hqvs =>
              obtain ⟨b, hbmem, hbget⟩ :=
                collectOutputs_mem_bwd mem rest (cost + addrCost a) vs _ hc q hqvs
              exact ⟨b, Or.inr hbmem, hbget⟩

theorem collectOutputs_nodup (mem : Mem) :
    (outs : List Nat) → (cost : Nat) → (actual : List Poly) → (finalCost : Nat) →
    collectOutputs mem cost outs = some (actual, finalCost) →
    allDistinctPolys actual = true → NoDupNat outs
  | [], _, _, _, _, _ => True.intro
  | a :: rest, cost, actual, finalCost, h, hdist => by
    unfold collectOutputs at h
    split at h
    · cases h
    · have ⟨om, hm⟩ : ∃ om, memGet mem a = om := ⟨_, rfl⟩
      have ⟨oc, hc⟩ : ∃ oc, collectOutputs mem (cost + addrCost a) rest = oc := ⟨_, rfl⟩
      rw [hm, hc] at h
      cases om with
      | none =>
        cases oc <;> cases h
      | some v =>
        cases oc with
        | none => cases h
        | some pair =>
          cases pair with
          | mk vs fc =>
            cases h
            have ⟨hnot, hd_vs⟩ := bool_and_eq_true hdist
            have hna : ¬ MemNat a rest := by
              intro hain
              obtain ⟨q, hqget, hqmem⟩ :=
                collectOutputs_mem_fwd mem rest (cost + addrCost a) vs _ hc a hain
              have hsome : some v = some q := Eq.trans (Eq.symm hm) hqget
              injection hsome with hvq
              exact notMemPoly_ne v vs hnot q hqmem hvq
            exact ⟨hna, collectOutputs_nodup mem rest (cost + addrCost a) vs _ hc hd_vs⟩

theorem expectedOutputs_len : (expectedMatmulOutputs 4).length = 16 := rfl
theorem expectedOutputs_distinct : allDistinctPolys (expectedMatmulOutputs 4) = true := rfl

theorem exit_cost_ge_50 (mem : Mem) (outs : List Nat) (cost finalCost : Nat)
    (hcol : collectOutputs mem cost outs = some (expectedMatmulOutputs 4, finalCost)) :
    50 ≤ outs.foldl (fun acc a => acc + addrCost a) 0 := by
  have ⟨hlen, hpos⟩ := collectOutputs_len_pos mem outs cost (expectedMatmulOutputs 4) finalCost hcol
  have hnd := collectOutputs_nodup mem outs cost (expectedMatmulOutputs 4) finalCost hcol expectedOutputs_distinct
  have hge := distinct_pos_cost_ge outs hpos hnd
  rw [hlen, expectedOutputs_len, seqCost_1_16] at hge
  have hfold := foldl_addrCost_eq outs 0
  omega

/-!
  Part 3: Variable Dependency Invariant & Essential Input First-Reads (`opsCost ≥ 137`)
-/

def singleVarPoly (u : Nat) : Poly := [([u], (1 : Int))]

theorem singleVarPoly_inj {u v : Nat} (h : singleVarPoly u = singleVarPoly v) : u = v := by
  unfold singleVarPoly at h
  injection h with h1 _
  injection h1 with h2 _
  injection h2 with h3 _

def monomHasVar (u : Nat) : Monom → Bool
  | [] => false
  | x :: xs => (x == u) || monomHasVar u xs

def polyHasVar (u : Nat) : Poly → Bool
  | [] => false
  | (m, _) :: rest => monomHasVar u m || polyHasVar u rest

theorem polyHasVar_polyInsert (u : Nat) (m : Monom) (c : Int) (hm : monomHasVar u m = false) :
    (p : Poly) → polyHasVar u p = false → polyHasVar u (polyInsert m c p) = false
  | [], _ => by
    unfold polyInsert
    split
    · rfl
    · simp only [polyHasVar]
      exact bool_or_of_both_false hm rfl
  | (m', c') :: rest, hp => by
    have ⟨hm', hrest⟩ := bool_or_eq_false hp
    unfold polyInsert
    split
    · dsimp only
      split
      · exact hrest
      · simp only [polyHasVar]
        exact bool_or_of_both_false hm' hrest
    · split
      · split
        · exact hp
        · simp only [polyHasVar]
          exact bool_or_of_both_false hm (bool_or_of_both_false hm' hrest)
      · simp only [polyHasVar]
        exact bool_or_of_both_false hm' (polyHasVar_polyInsert u m c hm rest hrest)

theorem polyHasVar_foldl_addSign (u : Nat) (sign : Int) :
    (q p : Poly) → polyHasVar u p = false → polyHasVar u q = false →
    polyHasVar u (q.foldl (fun acc (m, c) => polyInsert m (sign * c) acc) p) = false
  | [], p, hp, _ => hp
  | (m, c) :: rest, p, hp, hq => by
    have ⟨hm, hrest⟩ := bool_or_eq_false hq
    have hp' := polyHasVar_polyInsert u m (sign * c) hm p hp
    exact polyHasVar_foldl_addSign u sign rest (polyInsert m (sign * c) p) hp' hrest

theorem polyHasVar_polyAdd (u : Nat) (p q : Poly)
    (hp : polyHasVar u p = false) (hq : polyHasVar u q = false) :
    polyHasVar u (polyAdd p q) = false :=
  polyHasVar_foldl_addSign u 1 q p hp hq

theorem polyHasVar_polySub (u : Nat) (p q : Poly)
    (hp : polyHasVar u p = false) (hq : polyHasVar u q = false) :
    polyHasVar u (polySub p q) = false :=
  polyHasVar_foldl_addSign u (-1) q p hp hq

theorem monomHasVar_insertSorted (u x : Nat) (hx : (x == u) = false) :
    (ys : Monom) → monomHasVar u ys = false → monomHasVar u (insertSorted x ys) = false
  | [], _ => by
    simp only [insertSorted, monomHasVar]
    exact bool_or_of_both_false hx rfl
  | y :: ys, hys => by
    have ⟨hy, hys'⟩ := bool_or_eq_false hys
    unfold insertSorted
    split
    · simp only [monomHasVar]
      exact bool_or_of_both_false hx (bool_or_of_both_false hy hys')
    · simp only [monomHasVar]
      exact bool_or_of_both_false hy (monomHasVar_insertSorted u x hx ys hys')

theorem monomHasVar_monomMul (u : Nat) :
    (xs ys : Monom) → monomHasVar u xs = false → monomHasVar u ys = false →
    monomHasVar u (monomMul xs ys) = false
  | [], _, _, hys => hys
  | x :: xs, ys, hxs, hys => by
    have ⟨hx, hxs'⟩ := bool_or_eq_false hxs
    exact monomHasVar_insertSorted u x hx (monomMul xs ys) (monomHasVar_monomMul u xs ys hxs' hys)

theorem polyHasVar_mulInner (u : Nat) (m1 : Monom) (c1 : Int) (hm1 : monomHasVar u m1 = false) :
    (q acc : Poly) → polyHasVar u acc = false → polyHasVar u q = false →
    polyHasVar u (q.foldl (fun acc2 (m2, c2) => polyInsert (monomMul m1 m2) (c1 * c2) acc2) acc) = false
  | [], acc, hacc, _ => hacc
  | (m2, c2) :: qrest, acc, hacc, hq => by
    have ⟨hm2, hqrest⟩ := bool_or_eq_false hq
    have hmm := monomHasVar_monomMul u m1 m2 hm1 hm2
    have hacc' := polyHasVar_polyInsert u (monomMul m1 m2) (c1 * c2) hmm acc hacc
    exact polyHasVar_mulInner u m1 c1 hm1 qrest (polyInsert (monomMul m1 m2) (c1 * c2) acc) hacc' hqrest

theorem polyHasVar_mulOuter (u : Nat) (q : Poly) (hq : polyHasVar u q = false) :
    (p acc : Poly) → polyHasVar u acc = false → polyHasVar u p = false →
    polyHasVar u (p.foldl (fun acc (m1, c1) =>
      q.foldl (fun acc2 (m2, c2) => polyInsert (monomMul m1 m2) (c1 * c2) acc2) acc) acc) = false
  | [], acc, hacc, _ => hacc
  | (m1, c1) :: prest, acc, hacc, hp => by
    have ⟨hm1, hprest⟩ := bool_or_eq_false hp
    have hacc' := polyHasVar_mulInner u m1 c1 hm1 q acc hacc hq
    exact polyHasVar_mulOuter u q hq prest _ hacc' hprest

theorem polyHasVar_polyMulChecked (u : Nat) (p q prod : Poly)
    (hp : polyHasVar u p = false) (hq : polyHasVar u q = false)
    (hmul : polyMulChecked p q = some prod) : polyHasVar u prod = false := by
  unfold polyMulChecked at hmul
  split at hmul
  · cases hmul
    rfl
  · split at hmul
    · cases hmul
    · cases hmul
      exact polyHasVar_mulOuter u q hq p [] rfl hp

/-! ### Instruction Operand Reads & Execution Invariants -/

def instReads : Inst → List Nat
  | .copy _ src => [src]
  | .add _ s1 s2 => [s1, s2]
  | .sub _ s1 s2 => [s1, s2]
  | .mul _ s1 s2 => [s1, s2]

def opsReads : List Inst → List Nat
  | [] => []
  | inst :: rest => instReads inst ++ opsReads rest

theorem memNat_append (x : Nat) :
    (xs ys : List Nat) → (MemNat x (xs ++ ys) ↔ MemNat x xs ∨ MemNat x ys)
  | [], _ => ⟨fun h => Or.inr h, fun h => match h with | Or.inl f => False.elim f | Or.inr h' => h'⟩
  | z :: zs, ys => by
    change (x = z ∨ MemNat x (zs ++ ys)) ↔ ((x = z ∨ MemNat x zs) ∨ MemNat x ys)
    have ih := memNat_append x zs ys
    exact ⟨
      fun h => match h with
        | Or.inl hxz => Or.inl (Or.inl hxz)
        | Or.inr hrest => match ih.mp hrest with
          | Or.inl hzs => Or.inl (Or.inr hzs)
          | Or.inr hys => Or.inr hys,
      fun h => match h with
        | Or.inl (Or.inl hxz) => Or.inl hxz
        | Or.inl (Or.inr hzs) => Or.inr (ih.mpr (Or.inl hzs))
        | Or.inr hys => Or.inr (ih.mpr (Or.inr hys))
    ⟩

theorem instReadCost_eq (i : Inst) : instReadCost i = sumAddrCost (instReads i) := by
  cases i <;> simp only [instReadCost, instReads, sumAddrCost] <;> omega

theorem foldl_ops_cost_eq :
    (ops : List Inst) → (init : Nat) →
    ops.foldl (fun acc i => acc + instReadCost i) init = init + sumAddrCost (opsReads ops)
  | [], init => by
    change init = init + 0
    omega
  | i :: rest, init => by
    change rest.foldl (fun acc inst => acc + instReadCost inst) (init + instReadCost i) =
      init + sumAddrCost (instReads i ++ opsReads rest)
    have ih := foldl_ops_cost_eq rest (init + instReadCost i)
    have hi := instReadCost_eq i
    have happ := sumAddrCost_append (instReads i) (opsReads rest)
    omega

theorem ge_one_of_guard2 {d s : Nat} (h : ¬ (d < 1 || s < 1) = true) : 1 ≤ s := by
  cases s with
  | zero =>
    exfalso
    apply h
    exact bool_or_true_right _
  | succ _ => omega

theorem ge_one_of_guard3 {d s1 s2 : Nat} (h : ¬ (d < 1 || s1 < 1 || s2 < 1) = true) :
    1 ≤ s1 ∧ 1 ≤ s2 := by
  constructor
  · cases s1 with
    | zero =>
      exfalso
      apply h
      exact bool_or_true_mid _ _
    | succ _ => omega
  · cases s2 with
    | zero =>
      exfalso
      apply h
      exact bool_or_true_right _
    | succ _ => omega

theorem stepInst_allGe_one {mem mem' : Mem} {cost cost' : Nat} {inst : Inst}
    (h : stepInst mem cost inst = some (mem', cost')) : AllGe 1 (instReads inst) := by
  cases inst with
  | copy dst src =>
    simp only [stepInst] at h
    split at h
    · cases h
    · next hg => exact ⟨ge_one_of_guard2 hg, True.intro⟩
  | add dst s1 s2 =>
    simp only [stepInst] at h
    split at h
    · cases h
    · next hg =>
      have ⟨h1, h2⟩ := ge_one_of_guard3 hg
      exact ⟨h1, ⟨h2, True.intro⟩⟩
  | sub dst s1 s2 =>
    simp only [stepInst] at h
    split at h
    · cases h
    · next hg =>
      have ⟨h1, h2⟩ := ge_one_of_guard3 hg
      exact ⟨h1, ⟨h2, True.intro⟩⟩
  | mul dst s1 s2 =>
    simp only [stepInst] at h
    split at h
    · cases h
    · next hg =>
      have ⟨h1, h2⟩ := ge_one_of_guard3 hg
      exact ⟨h1, ⟨h2, True.intro⟩⟩

theorem runOps_allGe_one :
    (ops : List Inst) → (mem finalMem : Mem) → (cost finalCost : Nat) →
    runOps mem cost ops = some (finalMem, finalCost) → AllGe 1 (opsReads ops)
  | [], _, _, _, _, _ => True.intro
  | inst :: rest, mem, finalMem, cost, finalCost, hrun => by
    unfold runOps at hrun
    have ⟨os, hs⟩ : ∃ os, stepInst mem cost inst = os := ⟨_, rfl⟩
    rw [hs] at hrun
    cases os with
    | none => cases hrun
    | some pair =>
      cases pair with
      | mk mem1 cost1 =>
        exact allGe_append 1 (instReads inst) (opsReads rest)
          (stepInst_allGe_one hs)
          (runOps_allGe_one rest mem1 finalMem cost1 finalCost hrun)

def VarBoundInv (u a : Nat) (mem : Mem) : Prop :=
  ∀ b q, memGet mem b = some q → (b = a ∧ q = singleVarPoly u) ∨ polyHasVar u q = false

theorem varBoundInv_get_ne {u a s : Nat} {v : Poly} {mem : Mem}
    (hinv : VarBoundInv u a mem) (hne : s ≠ a) (hm : memGet mem s = some v) :
    polyHasVar u v = false := by
  cases hinv s v hm with
  | inl h => exact absurd h.1 hne
  | inr h => exact h

theorem varBoundInv_memSet {u a dst : Nat} {res : Poly} {mem : Mem}
    (hinv : VarBoundInv u a mem) (hres : polyHasVar u res = false) :
    VarBoundInv u a (memSet mem dst res) := by
  intro b q hget
  rw [memGet_memSet] at hget
  have ⟨b0, hdb⟩ : ∃ b0, (dst == b) = b0 := ⟨_, rfl⟩
  rw [hdb] at hget
  cases b0 with
  | false => exact hinv b q hget
  | true =>
    cases hget
    exact Or.inr hres

theorem stepInst_preserves_VarBoundInv {u a : Nat} {mem mem' : Mem} {cost cost' : Nat} {inst : Inst}
    (hinv : VarBoundInv u a mem) (hnread : ¬ MemNat a (instReads inst))
    (hstep : stepInst mem cost inst = some (mem', cost')) : VarBoundInv u a mem' := by
  cases inst with
  | copy dst src =>
    have hne : src ≠ a := fun h => hnread (Or.inl (Eq.symm h))
    simp only [stepInst] at hstep
    split at hstep
    · cases hstep
    · have ⟨om, hm⟩ : ∃ om, memGet mem src = om := ⟨_, rfl⟩
      rw [hm] at hstep
      cases om with
      | none => cases hstep
      | some v =>
        cases hstep
        exact varBoundInv_memSet hinv (varBoundInv_get_ne hinv hne hm)
  | add dst s1 s2 =>
    have hne1 : s1 ≠ a := fun h => hnread (Or.inl (Eq.symm h))
    have hne2 : s2 ≠ a := fun h => hnread (Or.inr (Or.inl (Eq.symm h)))
    simp only [stepInst] at hstep
    split at hstep
    · cases hstep
    · have ⟨om1, hm1⟩ : ∃ om1, memGet mem s1 = om1 := ⟨_, rfl⟩
      have ⟨om2, hm2⟩ : ∃ om2, memGet mem s2 = om2 := ⟨_, rfl⟩
      rw [hm1, hm2] at hstep
      cases om1 with
      | none =>
        cases om2 <;> cases hstep
      | some v1 =>
        cases om2 with
        | none => cases hstep
        | some v2 =>
          cases hstep
          have hv1 := varBoundInv_get_ne hinv hne1 hm1
          have hv2 := varBoundInv_get_ne hinv hne2 hm2
          exact varBoundInv_memSet hinv (polyHasVar_polyAdd u v1 v2 hv1 hv2)
  | sub dst s1 s2 =>
    have hne1 : s1 ≠ a := fun h => hnread (Or.inl (Eq.symm h))
    have hne2 : s2 ≠ a := fun h => hnread (Or.inr (Or.inl (Eq.symm h)))
    simp only [stepInst] at hstep
    split at hstep
    · cases hstep
    · have ⟨om1, hm1⟩ : ∃ om1, memGet mem s1 = om1 := ⟨_, rfl⟩
      have ⟨om2, hm2⟩ : ∃ om2, memGet mem s2 = om2 := ⟨_, rfl⟩
      rw [hm1, hm2] at hstep
      cases om1 with
      | none =>
        cases om2 <;> cases hstep
      | some v1 =>
        cases om2 with
        | none => cases hstep
        | some v2 =>
          cases hstep
          have hv1 := varBoundInv_get_ne hinv hne1 hm1
          have hv2 := varBoundInv_get_ne hinv hne2 hm2
          exact varBoundInv_memSet hinv (polyHasVar_polySub u v1 v2 hv1 hv2)
  | mul dst s1 s2 =>
    have hne1 : s1 ≠ a := fun h => hnread (Or.inl (Eq.symm h))
    have hne2 : s2 ≠ a := fun h => hnread (Or.inr (Or.inl (Eq.symm h)))
    simp only [stepInst] at hstep
    split at hstep
    · cases hstep
    · have ⟨om1, hm1⟩ : ∃ om1, memGet mem s1 = om1 := ⟨_, rfl⟩
      have ⟨om2, hm2⟩ : ∃ om2, memGet mem s2 = om2 := ⟨_, rfl⟩
      rw [hm1, hm2] at hstep
      cases om1 with
      | none =>
        cases om2 <;> cases hstep
      | some v1 =>
        cases om2 with
        | none => cases hstep
        | some v2 =>
          dsimp only at hstep
          have ⟨op, hmul⟩ : ∃ op, polyMulChecked v1 v2 = op := ⟨_, rfl⟩
          rw [hmul] at hstep
          cases op with
          | none => cases hstep
          | some prod =>
            cases hstep
            have hv1 := varBoundInv_get_ne hinv hne1 hm1
            have hv2 := varBoundInv_get_ne hinv hne2 hm2
            exact varBoundInv_memSet hinv (polyHasVar_polyMulChecked u v1 v2 prod hv1 hv2 hmul)

theorem runOps_preserves_VarBoundInv (u a : Nat) :
    (ops : List Inst) → (mem finalMem : Mem) → (cost finalCost : Nat) →
    VarBoundInv u a mem → ¬ MemNat a (opsReads ops) →
    runOps mem cost ops = some (finalMem, finalCost) → VarBoundInv u a finalMem
  | [], mem, finalMem, _, _, hinv, _, hrun => by
    unfold runOps at hrun
    cases hrun
    exact hinv
  | inst :: rest, mem, finalMem, cost, finalCost, hinv, hnread, hrun => by
    have hn1 : ¬ MemNat a (instReads inst) :=
      fun h => hnread ((memNat_append a (instReads inst) (opsReads rest)).mpr (Or.inl h))
    have hn2 : ¬ MemNat a (opsReads rest) :=
      fun h => hnread ((memNat_append a (instReads inst) (opsReads rest)).mpr (Or.inr h))
    unfold runOps at hrun
    have ⟨os, hs⟩ : ∃ os, stepInst mem cost inst = os := ⟨_, rfl⟩
    rw [hs] at hrun
    cases os with
    | none => cases hrun
    | some pair =>
      cases pair with
      | mk mem1 cost1 =>
        exact runOps_preserves_VarBoundInv u a rest mem1 finalMem cost1 finalCost
          (stepInst_preserves_VarBoundInv hinv hn1 hs) hn2 hrun

/-! ### Initial Memory Input Address Extraction & 32-Input Cost Bound -/

def upTo : Nat → List Nat
  | 0 => []
  | k + 1 => k :: upTo k

theorem length_upTo : (k : Nat) → (upTo k).length = k
  | 0 => rfl
  | k + 1 => by
    simp only [upTo, List.length]
    have ih := length_upTo k
    omega

theorem memNat_upTo_lt : (k u : Nat) → MemNat u (upTo k) → u < k
  | 0, _, h => False.elim h
  | k + 1, u, h => by
    cases h with
    | inl heq => omega
    | inr hrest =>
      have ih := memNat_upTo_lt k u hrest
      omega

theorem noDupNat_upTo : (k : Nat) → NoDupNat (upTo k)
  | 0 => True.intro
  | k + 1 => ⟨fun h => (by have hlt := memNat_upTo_lt k k h; omega), noDupNat_upTo k⟩

def allTrue (f : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => f x && allTrue f xs

theorem allTrue_mem (f : Nat → Bool) :
    (xs : List Nat) → allTrue f xs = true → ∀ u, MemNat u xs → f u = true
  | [], _, _, hmem => False.elim hmem
  | x :: xs, hall, u, hmem => by
    have ⟨hfx, hrest⟩ := bool_and_eq_true hall
    cases hmem with
    | inl hux => rw [hux]; exact hfx
    | inr hin => exact allTrue_mem f xs hrest u hin

def validVarList (u : Nat) : List Poly → Bool
  | [] => true
  | q :: qs =>
    (if polyHasVar u q = true then if q = singleVarPoly u then true else false else true) &&
      validVarList u qs

theorem validVarList_mem (u : Nat) :
    (qs : List Poly) → validVarList u qs = true →
    ∀ q, MemPoly q qs → polyHasVar u q = true → q = singleVarPoly u
  | [], _, _, hmem, _ => False.elim hmem
  | r :: rs, hval, q, hmem, hvar => by
    have ⟨hr, hrs⟩ := bool_and_eq_true hval
    cases hmem with
    | inl hqr =>
      rw [← hqr, hvar] at hr
      change (if q = singleVarPoly u then true else false) = true at hr
      split at hr
      · next heq => exact heq
      · cases hr
    | inr hin => exact validVarList_mem u rs hrs q hin hvar

def hasNonTrivialVarOut (u : Nat) : List Poly → Bool
  | [] => false
  | q :: qs =>
    (if polyHasVar u q = true then if q = singleVarPoly u then false else true else false) ||
      hasNonTrivialVarOut u qs

theorem hasNonTrivialVarOut_eq_false (u : Nat) :
    (ps : List Poly) →
    (∀ q, MemPoly q ps → q = singleVarPoly u ∨ polyHasVar u q = false) →
    hasNonTrivialVarOut u ps = false
  | [], _ => rfl
  | q :: qs, h => by
    simp only [hasNonTrivialVarOut]
    have hhead : (if polyHasVar u q = true then if q = singleVarPoly u then false else true else false) = false := by
      cases h q (Or.inl rfl) with
      | inl hq =>
        rw [hq]
        simp
      | inr hvar =>
        rw [hvar]
        rfl
    have htail := hasNonTrivialVarOut_eq_false u qs (fun r hr => h r (Or.inr hr))
    exact bool_or_of_both_false hhead htail

theorem memGet_zip_mem :
    (xs : List Nat) → (ys : List Poly) → (b : Nat) → (q : Poly) →
    memGet (List.zip xs ys) b = some q → MemNat b xs ∧ MemPoly q ys
  | [], _, _, _, hget => by cases hget
  | _ :: _, [], _, _, hget => by cases hget
  | x :: xs, y :: ys, b, q, hget => by
    change memGet ((x, y) :: List.zip xs ys) b = some q at hget
    rw [memGet_cons] at hget
    have ⟨b0, hxb⟩ : ∃ b0, (x == b) = b0 := ⟨_, rfl⟩
    rw [hxb] at hget
    cases b0 with
    | false =>
      have ⟨hbx, hqy⟩ := memGet_zip_mem xs ys b q hget
      exact ⟨Or.inr hbx, Or.inr hqy⟩
    | true =>
      cases hget
      have hxeq : x = b := (nat_beq_iff x b).mp hxb
      exact ⟨Or.inl (Eq.symm hxeq), Or.inl rfl⟩

theorem memGet_zip_unique :
    (xs : List Nat) → (ys : List Poly) → allDistinctPolys ys = true →
    (a1 a2 : Nat) → (q : Poly) →
    memGet (List.zip xs ys) a1 = some q →
    memGet (List.zip xs ys) a2 = some q →
    a1 = a2
  | [], _, _, _, _, _, h1, _ => by cases h1
  | _ :: _, [], _, _, _, _, h1, _ => by cases h1
  | x :: xs, y :: ys, hdist, a1, a2, q, h1, h2 => by
    have ⟨hnot, hdrest⟩ := bool_and_eq_true hdist
    change memGet ((x, y) :: List.zip xs ys) a1 = some q at h1
    change memGet ((x, y) :: List.zip xs ys) a2 = some q at h2
    rw [memGet_cons] at h1
    rw [memGet_cons] at h2
    have ⟨b1, hx1⟩ : ∃ b1, (x == a1) = b1 := ⟨_, rfl⟩
    have ⟨b2, hx2⟩ : ∃ b2, (x == a2) = b2 := ⟨_, rfl⟩
    rw [hx1] at h1
    rw [hx2] at h2
    cases b1 with
    | false =>
      cases b2 with
      | false => exact memGet_zip_unique xs ys hdrest a1 a2 q h1 h2
      | true =>
        cases h2
        have ⟨_, hqy⟩ := memGet_zip_mem xs ys a1 y h1
        exact False.elim (notMemPoly_ne y ys hnot y hqy rfl)
    | true =>
      cases b2 with
      | false =>
        cases h1
        have ⟨_, hqy⟩ := memGet_zip_mem xs ys a2 y h2
        exact False.elim (notMemPoly_ne y ys hnot y hqy rfl)
      | true =>
        have e1 : x = a1 := (nat_beq_iff x a1).mp hx1
        have e2 : x = a2 := (nat_beq_iff x a2).mp hx2
        omega

def findVarAddr (m : Mem) (target : Poly) : List Nat → Option Nat
  | [] => none
  | a :: as =>
    match memGet m a with
    | some q => if q = target then some a else findVarAddr m target as
    | none => findVarAddr m target as

theorem findVarAddr_some (m : Mem) (target : Poly) :
    (ins : List Nat) → (a : Nat) →
    findVarAddr m target ins = some a → memGet m a = some target
  | [], _, h => by cases h
  | x :: xs, a, h => by
    unfold findVarAddr at h
    have ⟨om, hm⟩ : ∃ om, memGet m x = om := ⟨_, rfl⟩
    rw [hm] at h
    cases om with
    | none => exact findVarAddr_some m target xs a h
    | some q =>
      dsimp only at h
      split at h
      · next hqt =>
        cases h
        rw [← hqt]
        exact hm
      · exact findVarAddr_some m target xs a h

theorem findVarAddr_none (m : Mem) (target : Poly) :
    (ins : List Nat) → findVarAddr m target ins = none →
    ∀ b, MemNat b ins → memGet m b ≠ some target
  | [], _, _, hmem => False.elim hmem
  | x :: xs, h, b, hmem => by
    unfold findVarAddr at h
    have ⟨om, hm⟩ : ∃ om, memGet m x = om := ⟨_, rfl⟩
    rw [hm] at h
    cases om with
    | none =>
      cases hmem with
      | inl hbx => rw [hbx, hm]; intro hc; cases hc
      | inr hin => exact findVarAddr_none m target xs h b hin
    | some q =>
      dsimp only at h
      split at h
      · cases h
      · next hne =>
        cases hmem with
        | inl hbx =>
          rw [hbx, hm]
          intro hc
          cases hc
          exact hne rfl
        | inr hin => exact findVarAddr_none m target xs h b hin

theorem symbolicInputs_distinct : allDistinctPolys (symbolicInputs 4) = true := rfl

theorem symbolicInputs_validVars :
    allTrue (fun u => validVarList u (symbolicInputs 4)) (upTo 32) = true := rfl

theorem expectedOutputs_hasVars :
    allTrue (fun u => hasNonTrivialVarOut u (expectedMatmulOutputs 4)) (upTo 32) = true := rfl

theorem var_has_input_addr (ins : List Nat) (ops : List Inst) (outs : List Nat)
    (finalMem : Mem) (opsCost simCost : Nat)
    (hrun : runOps (List.zip ins (symbolicInputs 4)) 0 ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost outs = some (expectedMatmulOutputs 4, simCost))
    (u : Nat) (hu : MemNat u (upTo 32)) :
    match findVarAddr (List.zip ins (symbolicInputs 4)) (singleVarPoly u) ins with
    | none => False
    | some a =>
      MemNat a (opsReads ops) ∧
      1 ≤ a ∧
      memGet (List.zip ins (symbolicInputs 4)) a = some (singleVarPoly u) := by
  have hval : validVarList u (symbolicInputs 4) = true :=
    allTrue_mem _ (upTo 32) symbolicInputs_validVars u hu
  have hout : hasNonTrivialVarOut u (expectedMatmulOutputs 4) = true :=
    allTrue_mem _ (upTo 32) expectedOutputs_hasVars u hu
  have hge_ops : AllGe 1 (opsReads ops) :=
    runOps_allGe_one ops (List.zip ins (symbolicInputs 4)) finalMem 0 opsCost hrun
  have hmem_bwd :=
    collectOutputs_mem_bwd finalMem outs opsCost (expectedMatmulOutputs 4) simCost hcol
  have ⟨of, hf⟩ : ∃ of, findVarAddr (List.zip ins (symbolicInputs 4)) (singleVarPoly u) ins = of := ⟨_, rfl⟩
  rw [hf]
  cases of with
  | none =>
    have hinv0 : VarBoundInv u 0 (List.zip ins (symbolicInputs 4)) := by
      intro b q hget
      have ⟨bv, hv⟩ : ∃ bv, polyHasVar u q = bv := ⟨_, rfl⟩
      cases bv with
      | false => exact Or.inr hv
      | true =>
        have ⟨hbin, hqin⟩ := memGet_zip_mem ins (symbolicInputs 4) b q hget
        have hqeq : q = singleVarPoly u := validVarList_mem u (symbolicInputs 4) hval q hqin hv
        rw [hqeq] at hget
        exact False.elim (findVarAddr_none _ (singleVarPoly u) ins hf b hbin hget)
    have hn0 : ¬ MemNat 0 (opsReads ops) := by
      intro h0
      have := allGe_memNat 1 0 (opsReads ops) hge_ops h0
      omega
    have hinvF := runOps_preserves_VarBoundInv u 0 ops _ finalMem 0 opsCost hinv0 hn0 hrun
    have hfalse : hasNonTrivialVarOut u (expectedMatmulOutputs 4) = false := by
      apply hasNonTrivialVarOut_eq_false u (expectedMatmulOutputs 4)
      intro q hq
      obtain ⟨b, _, hbget⟩ := hmem_bwd q hq
      cases hinvF b q hbget with
      | inl hba => exact Or.inl hba.2
      | inr hvf => exact Or.inr hvf
    rw [hout] at hfalse
    cases hfalse
  | some a =>
    have hma : memGet (List.zip ins (symbolicInputs 4)) a = some (singleVarPoly u) :=
      findVarAddr_some _ (singleVarPoly u) ins a hf
    have hinvA : VarBoundInv u a (List.zip ins (symbolicInputs 4)) := by
      intro b q hget
      have ⟨bv, hv⟩ : ∃ bv, polyHasVar u q = bv := ⟨_, rfl⟩
      cases bv with
      | false => exact Or.inr hv
      | true =>
        have ⟨_, hqin⟩ := memGet_zip_mem ins (symbolicInputs 4) b q hget
        have hqeq : q = singleVarPoly u := validVarList_mem u (symbolicInputs 4) hval q hqin hv
        rw [hqeq] at hget
        have hba : b = a :=
          memGet_zip_unique ins (symbolicInputs 4) symbolicInputs_distinct b a (singleVarPoly u) hget hma
        exact Or.inl ⟨hba, hqeq⟩
    have ha_read : MemNat a (opsReads ops) := by
      cases memNat_or_not a (opsReads ops) with
      | inl hin => exact hin
      | inr hnin =>
        exfalso
        have hinvF := runOps_preserves_VarBoundInv u a ops _ finalMem 0 opsCost hinvA hnin hrun
        have hfalse : hasNonTrivialVarOut u (expectedMatmulOutputs 4) = false := by
          apply hasNonTrivialVarOut_eq_false u (expectedMatmulOutputs 4)
          intro q hq
          obtain ⟨b, _, hbget⟩ := hmem_bwd q hq
          cases hinvF b q hbget with
          | inl hba => exact Or.inl hba.2
          | inr hvf => exact Or.inr hvf
        rw [hout] at hfalse
        cases hfalse
    have ha1 : 1 ≤ a := allGe_memNat 1 a (opsReads ops) hge_ops ha_read
    exact ⟨ha_read, ha1, hma⟩

def extractVarAddrs (m : Mem) (ins : List Nat) : List Nat → List Nat
  | [] => []
  | u :: us =>
    match findVarAddr m (singleVarPoly u) ins with
    | some a => a :: extractVarAddrs m ins us
    | none => extractVarAddrs m ins us

theorem extractVarAddrs_cons_some (m : Mem) (ins : List Nat) (u a : Nat) (us : List Nat)
    (hf : findVarAddr m (singleVarPoly u) ins = some a) :
    extractVarAddrs m ins (u :: us) = a :: extractVarAddrs m ins us := by
  simp only [extractVarAddrs, hf]

theorem extractVarAddrs_props (ins : List Nat) (ops : List Inst) (outs : List Nat)
    (finalMem : Mem) (opsCost simCost : Nat)
    (hrun : runOps (List.zip ins (symbolicInputs 4)) 0 ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost outs = some (expectedMatmulOutputs 4, simCost)) :
    (us : List Nat) → (∀ u, MemNat u us → MemNat u (upTo 32)) → NoDupNat us →
    (extractVarAddrs (List.zip ins (symbolicInputs 4)) ins us).length = us.length ∧
    AllGe 1 (extractVarAddrs (List.zip ins (symbolicInputs 4)) ins us) ∧
    NoDupNat (extractVarAddrs (List.zip ins (symbolicInputs 4)) ins us) ∧
    (∀ z, MemNat z (extractVarAddrs (List.zip ins (symbolicInputs 4)) ins us) →
      MemNat z (opsReads ops) ∧
      ∃ u, MemNat u us ∧ memGet (List.zip ins (symbolicInputs 4)) z = some (singleVarPoly u))
  | [], _, _ =>
    ⟨rfl, True.intro, True.intro, fun _ h => False.elim h⟩
  | u :: us, hsub, ⟨hnu, hnd_us⟩ => by
    have hu : MemNat u (upTo 32) := hsub u (Or.inl rfl)
    have hv := var_has_input_addr ins ops outs finalMem opsCost simCost hrun hcol u hu
    have ⟨of, hf⟩ : ∃ of, findVarAddr (List.zip ins (symbolicInputs 4)) (singleVarPoly u) ins = of := ⟨_, rfl⟩
    rw [hf] at hv
    cases of with
    | none => exact False.elim hv
    | some a =>
      dsimp only at hv
      have hsub_us : ∀ w, MemNat w us → MemNat w (upTo 32) := fun w hw => hsub w (Or.inr hw)
      have ⟨ih_len, ih_ge, ih_nd, ih_mem⟩ :=
        extractVarAddrs_props ins ops outs finalMem opsCost simCost hrun hcol us hsub_us hnd_us
      simp only [extractVarAddrs_cons_some _ _ _ _ _ hf]
      have hna_tail : ¬ MemNat a (extractVarAddrs (List.zip ins (symbolicInputs 4)) ins us) := by
        intro hin
        obtain ⟨_, u', hu'_in, hmu'⟩ := ih_mem a hin
        have hsome : some (singleVarPoly u) = some (singleVarPoly u') :=
          Eq.trans (Eq.symm hv.2.2) hmu'
        injection hsome with hpoly
        have huu' : u = u' := singleVarPoly_inj hpoly
        rw [← huu'] at hu'_in
        exact hnu hu'_in
      refine ⟨(by simp only [List.length]; omega), ⟨hv.2.1, ih_ge⟩, ⟨hna_tail, ih_nd⟩, ?_⟩
      intro z hz
      cases hz with
      | inl hza =>
        rw [hza]
        exact ⟨hv.1, ⟨u, Or.inl rfl, hv.2.2⟩⟩
      | inr hz_tail =>
        obtain ⟨hz_ops, u', hu'_in, hmu'⟩ := ih_mem z hz_tail
        exact ⟨hz_ops, ⟨u', Or.inr hu'_in, hmu'⟩⟩

/-- Reusable decomposition of `opsCost` into the 32 essential input first-reads (`≥ 137`)
    plus all remaining operand reads (`removeList S (opsReads ops)`). -/
theorem ops_cost_ge_137 (ins : List Nat) (ops : List Inst) (outs : List Nat)
    (finalMem : Mem) (opsCost simCost : Nat)
    (hrun : runOps (List.zip ins (symbolicInputs 4)) 0 ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost outs = some (expectedMatmulOutputs 4, simCost)) :
    137 ≤ ops.foldl (fun acc i => acc + instReadCost i) 0 := by
  have ⟨hlen, hge, hnd, hmem⟩ :=
    extractVarAddrs_props ins ops outs finalMem opsCost simCost hrun hcol
      (upTo 32) (fun _ h => h) (noDupNat_upTo 32)
  have hS_cost : 137 ≤ sumAddrCost (extractVarAddrs (List.zip ins (symbolicInputs 4)) ins (upTo 32)) := by
    have h1 :=
      distinct_pos_cost_ge (extractVarAddrs (List.zip ins (symbolicInputs 4)) ins (upTo 32)) hge hnd
    rw [hlen, length_upTo 32, seqCost_1_32] at h1
    exact h1
  have hsub :
      ∀ z, MemNat z (extractVarAddrs (List.zip ins (symbolicInputs 4)) ins (upTo 32)) →
        MemNat z (opsReads ops) :=
    fun z hz => (hmem z hz).1
  have ⟨hrem_sum, _⟩ :=
    sumAddrCost_removeList
      (extractVarAddrs (List.zip ins (symbolicInputs 4)) ins (upTo 32))
      (opsReads ops) hnd hsub
  have hfold := foldl_ops_cost_eq ops 0
  omega

end Matmul4x4.Proofs.ExitAndInputs
