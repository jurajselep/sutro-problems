import Matmul4x4.Proofs.CutwidthM1

namespace Matmul4x4.Proofs.BackwardQuadraticReads

open Matmul4x4.Spec Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.CutwidthM1
open Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.FourUse

/-- Repeated paths to the same physical version cancel in a binary character. -/
def toggle (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: rest => if a = b then rest else b :: toggle a rest

def cancel (as : List Nat) : List Nat := as.foldr toggle []

def parity (value : Nat → Bool) : List Nat → Bool
  | [] => false
  | a :: rest => bxor (value a) (parity value rest)

private theorem parity_toggle (value : Nat → Bool) (a : Nat) (as : List Nat) :
    parity value (toggle a as) = bxor (value a) (parity value as) := by
  induction as with
  | nil => rfl
  | cons b rest ih =>
    by_cases h : a = b
    · subst b
      simp [toggle, parity, ← bxor_assoc, bxor_self, false_bxor]
    · simp [toggle, h, parity, ih, ← bxor_assoc, bxor_comm (value a) (value b)]

theorem parity_cancel (value : Nat → Bool) (as : List Nat) :
    parity value (cancel as) = parity value as := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    change parity value (toggle a (cancel rest)) = _
    rw [parity_toggle, ih]
    rfl

private theorem parity_append (value : Nat → Bool) (as bs : List Nat) :
    parity value (as ++ bs) = bxor (parity value as) (parity value bs) := by
  induction as with
  | nil => simp [parity, false_bxor]
  | cons a rest ih => simp [parity, ih, bxor_assoc]

def recoveryPorts (i : Inst) : List Nat :=
  if isMulInst i then [] else instSrcs i

def substitute (i : Inst) (as : List Nat) : List Nat :=
  as.flatMap fun a => if a = instDst i then recoveryPorts i else [a]

/-- Multiplication produces a fresh seed. The caller must annihilate its
projection whenever the backward character reaches that product. -/
def demand (ops : List Inst) (targets : List Nat) : List Nat :=
  match ops with
  | [] => cancel targets
  | i :: rest => cancel (substitute i (demand rest targets))

def observe (project : Poly → Bool) (m : Mem) (a : Nat) : Bool :=
  ((memGet m a).map project).getD false

private theorem output_parity (project : Poly → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = bxor (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = bxor (project x) (project y))
    {i : Inst} {m n : Mem} {c d : Nat}
    (hs : stepInst m c i = some (n,d))
    (hmul : isMulInst i = true → observe project n (instDst i) = false) :
    observe project n (instDst i) = parity (observe project m) (recoveryPorts i) := by
  cases i with
  | copy dst s =>
    obtain ⟨v,hv,rfl⟩ := stepInst_copy_inv hs
    simp [observe, instDst, recoveryPorts, instSrcs, isMulInst, parity, memGet_memSet_eq, hv, bxor_false]
  | add dst s t =>
    obtain ⟨x,y,hx,hy,rfl⟩ := stepInst_add_inv hs
    simp [observe, instDst, recoveryPorts, instSrcs, isMulInst, parity, memGet_memSet_eq, hx, hy, hadd, bxor_false]
  | sub dst s t =>
    obtain ⟨x,y,hx,hy,rfl⟩ := stepInst_sub_inv hs
    simp [observe, instDst, recoveryPorts, instSrcs, isMulInst, parity, memGet_memSet_eq, hx, hy, hsub, bxor_false]
  | mul dst s t => exact hmul rfl

private theorem parity_substitute (project : Poly → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = bxor (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = bxor (project x) (project y))
    {i : Inst} {m n : Mem} {c d : Nat} (hs : stepInst m c i = some (n,d))
    (as : List Nat)
    (hmul : instDst i ∈ as → isMulInst i = true → observe project n (instDst i) = false) :
    parity (observe project n) as = parity (observe project m) (substitute i as) := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    have hi := ih (fun ha => hmul (List.mem_cons_of_mem _ ha))
    change bxor (observe project n a) (parity (observe project n) rest) =
      parity (observe project m) ((if a = instDst i then recoveryPorts i else [a]) ++ substitute i rest)
    rw [hi, parity_append]
    by_cases ha : a = instDst i
    · subst a
      rw [ite_eq_left rfl, output_parity project hadd hsub hs (hmul (by simp))]
    · rw [ite_eq_right ha]
      simp [parity, observe, stepInst_other_eq hs ha, bxor_false]

/-- A character of the target ports equals the same character on the
backward cut demand when all reached fresh product contributions vanish. -/
theorem parity_demand (project : Poly → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = bxor (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = bxor (project x) (project y))
    (ops : List Inst) (targets : List Nat) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf))
    (hg : ∀ pre i rest m₁ m₂ c₁ c₂, ops = pre ++ i :: rest →
      runOps m c pre = some (m₁,c₁) → stepInst m₁ c₁ i = some (m₂,c₂) →
      instDst i ∈ demand rest targets → isMulInst i = true →
      observe project m₂ (instDst i) = false) :
    parity (observe project f) targets = parity (observe project m) (demand ops targets) := by
  induction ops generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact (parity_cancel _ _).symm
  | cons i rest ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨n,cn⟩ := state
      rw [hs] at hr
      have htail := ih hr (by
        intro pre j tail m₁ m₂ c₁ c₂ eq hrun hstep hd hm
        exact hg (i :: pre) j tail m₁ m₂ c₁ c₂ (by simp [eq])
          (by simpa only [runOps, hs] using hrun) hstep hd hm)
      change _ = parity (observe project m) (cancel (substitute i (demand rest targets)))
      rw [htail, parity_cancel]
      exact parity_substitute project hadd hsub hs (demand rest targets) (fun hd hm =>
        hg [] i rest m n c cn rfl rfl hs hd hm)

private theorem mem_toggle {a b : Nat} {as : List Nat} (h : a ∈ toggle b as) :
    a ∈ b :: as := by
  induction as with
  | nil => exact h
  | cons x rest ih =>
    by_cases he : b = x
    · simp only [toggle, he, ite_true] at h
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · simp only [toggle, he, ite_false, List.mem_cons] at h ⊢
      rcases h with hx | ht
      · exact Or.inr (Or.inl hx)
      · rcases List.mem_cons.mp (ih ht) with hb | hr
        · exact Or.inl hb
        · exact Or.inr (Or.inr hr)

theorem mem_of_mem_cancel {a : Nat} {as : List Nat} (h : a ∈ cancel as) : a ∈ as := by
  induction as with
  | nil => simp [cancel] at h
  | cons b rest ih =>
    change a ∈ toggle b (cancel rest) at h
    rcases List.mem_cons.mp (mem_toggle h) with hb | hr
    · exact List.mem_cons.mpr (Or.inl hb)
    · exact List.mem_cons_of_mem _ (ih hr)

/-- Any surviving cut term is read from its original cut version in the
recovery cone, or persists untouched to an exit. -/
theorem demand_cut_read (ops : List Inst) (targets : List Nat) {a : Nat}
    (ha : a ∈ demand ops targets) :
    (∃ pre i rest, ops = pre ++ i :: rest ∧ a ∉ pre.map instDst ∧
      instDst i ∈ demand rest targets ∧ a ∈ recoveryPorts i) ∨
    (a ∈ targets ∧ a ∉ ops.map instDst) := by
  induction ops with
  | nil =>
    exact Or.inr ⟨mem_of_mem_cancel ha, by simp⟩
  | cons i rest ih =>
    have h : a ∈ substitute i (demand rest targets) := mem_of_mem_cancel ha
    obtain ⟨b,hb,hs⟩ := List.mem_flatMap.mp h
    by_cases he : b = instDst i
    · subst b
      exact Or.inl ⟨[],i,rest,rfl,by simp,hb,by simpa using hs⟩
    · have hab : a = b := by simpa [he] using hs
      subst b
      rcases ih hb with ⟨pre,j,tail,eq,hp,hj,ha⟩ | ⟨ht,hw⟩
      · exact Or.inl ⟨i :: pre,j,tail,by simp [eq],by simp [he,hp],hj,ha⟩
      · exact Or.inr ⟨ht,by simp [he,hw]⟩

private theorem parity_false_of_zero (f : Nat → Bool) (as : List Nat)
    (h : ∀ a ∈ as, f a = false) : parity f as = false := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    simp [parity, h a (by simp), ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), bxor]

/-- A nonzero recovered character that vanishes on the cheap cut demand and
the reached fresh products forces an expensive nonmultiplication read,
before the expensive cut version is overwritten. Cheap targets exclude
the possibility of charging a value that merely persists to a target. -/
theorem expensive_recovery_read (project : Poly → Bool)
    (hadd : ∀ x y, project (polyAdd x y) = bxor (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = bxor (project x) (project y))
    (ops : List Inst) (targets : List Nat) (cap : Nat)
    {m f : Mem} {c cf : Nat} (hr : runOps m c ops = some (f,cf))
    (hg : ∀ pre i rest m₁ m₂ c₁ c₂, ops = pre ++ i :: rest →
      runOps m c pre = some (m₁,c₁) → stepInst m₁ c₁ i = some (m₂,c₂) →
      instDst i ∈ demand rest targets → isMulInst i = true →
      observe project m₂ (instDst i) = false)
    (hcheap : ∀ a ∈ demand ops targets, a ≤ cap → observe project m a = false)
    (htarget : ∀ a ∈ targets, a ≤ cap)
    (hne : parity (observe project f) targets = true) :
    ∃ a pre i rest, cap < a ∧ ops = pre ++ i :: rest ∧ a ∉ pre.map instDst ∧
      instDst i ∈ demand rest targets ∧ a ∈ recoveryPorts i ∧ observe project m a = true := by
  have hpar := parity_demand project hadd hsub ops targets hr hg
  have hex : ∃ a ∈ demand ops targets, observe project m a = true := by
    apply Classical.byContradiction
    intro h
    have hz := parity_false_of_zero (observe project m) (demand ops targets) (fun a ha => by
      cases he : observe project m a
      · rfl
      · exact False.elim (h ⟨a,ha,he⟩))
    simp [hne, hz] at hpar
  obtain ⟨a,ha,ho⟩ := hex
  have hgt : cap < a := by
    apply Classical.byContradiction
    intro h
    exact Bool.noConfusion (ho.symm.trans (hcheap a ha (Nat.le_of_not_gt h)))
  rcases demand_cut_read ops targets ha with ⟨pre,i,rest,he,hw,hd,hp⟩ | ⟨ht,_⟩
  · exact ⟨a,pre,i,rest,hgt,he,hw,hd,hp,ho⟩
  · exact False.elim (Nat.not_le_of_gt hgt (htarget a ht))

end Matmul4x4.Proofs.BackwardQuadraticReads
