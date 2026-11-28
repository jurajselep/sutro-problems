import Matmul4x4.Proofs.ParitySupport
import Matmul4x4.Proofs.TaggedAdjacency
import Matmul4x4.Proofs.GlobalEndpointBudget
import Matmul4x4.Proofs.PhysicalFrontierCuts

namespace Matmul4x4.Proofs.ExceptionalParityPath
open Pigeonhole CharacterRows ParitySupport

private def witnesses (a b : Fin 16) (c : Option (Fin 16)) :=
  (finList 16).filter (fun f => charBit f a && charBit f b &&
    (c.map (fun t => !charBit f t)).getD true)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem two_witnesses (a b : Fin 16) (c : Option (Fin 16))
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : b ≠ a)
    (hc : ∀ t ∈ c, t ≠ a ∧ t ≠ b) : 2 ≤ (witnesses a b c).length := by
  have h : (finList 16).all (fun a => (finList 16).all (fun b =>
      (a == 0 || b == 0 || b == a) ||
      (decide (2 ≤ (witnesses a b none).length) &&
        (finList 16).all (fun c => (c == a || c == b) ||
          decide (2 ≤ (witnesses a b (some c)).length))))) = true := by decide
  have ht := forall_fin_of_all _ (forall_fin_of_all _ h a) b
  simp only [beq_iff_eq, Bool.or_eq_true, ha, hb, hab, false_or,
    Bool.and_eq_true, decide_eq_true_eq] at ht
  cases c with
  | none => exact ht.1
  | some t =>
    obtain ⟨hna,hnb⟩ := hc t (by simp)
    have h' := forall_fin_of_all _ ht.2 t
    simpa only [beq_iff_eq, Bool.or_eq_true, hna, hnb, false_or,
      decide_eq_true_eq] using h'

private theorem exists_other (a b : Fin 16) (c : Option (Fin 16)) (exception : Fin 16)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : b ≠ a)
    (hc : ∀ t ∈ c, t ≠ a ∧ t ≠ b) :
    ∃ f, f ≠ exception ∧ charBit f a = true ∧ charBit f b = true ∧
      (c.map (fun t => !charBit f t)).getD true = true := by
  have hlen := two_witnesses a b c ha hb hab hc
  have nd : (witnesses a b c).Nodup :=
    (show (finList 16).Nodup by decide).filter _
  apply Classical.byContradiction
  intro h
  have all (f : Fin 16) (hf : f ∈ witnesses a b c) : f = exception := by
    have bits := (List.mem_filter.mp hf).2
    simp only [Bool.and_eq_true] at bits
    apply Classical.byContradiction
    intro hne
    exact h ⟨f,hne,bits.1.1,bits.1.2,bits.2⟩
  have bound : (witnesses a b c).length ≤ 1 := by
    cases hs : witnesses a b c with
    | nil => simp
    | cons u us =>
      cases us with
      | nil => simp
      | cons v vs =>
        have hu := all u (by simp [hs])
        have hv := all v (by simp [hs])
        have hn := (List.nodup_cons.mp (hs ▸ nd)).1
        exact (hn (by simp [hu, hv])).elim
  omega

/-- Attempt 103's odd-path induction survives one arbitrary exceptional character. -/
theorem path_tail_even_except (rest : List (Fin 16)) (a exception : Fin 16) (ha : a ≠ 0)
    (htags : distinctNext a rest)
    (hruns : ∀ f, f ≠ exception → charBit f a = true →
      oddRuns (rest.map (charBit f)) (some true) = true) :
    rest.length % 2 = 0 := by
  match rest with
  | [] => rfl
  | [b] =>
    obtain ⟨f,hne,hfa,hfb,_⟩ :=
      exists_other a b none exception ha htags.1 htags.2.1 (by simp)
    have hz := hruns f hne hfa
    simp [hfb, oddRuns] at hz
  | b :: c :: rest =>
    have hc : c = a := by
      apply Classical.byContradiction
      intro h
      obtain ⟨f,hne,hfa,hfb,hfc⟩ := exists_other a b (some c) exception
        ha htags.1 htags.2.1 (by simpa using And.intro h htags.2.2.2.1)
      have hz := hruns f hne hfa
      simp [hfb, show charBit f c = false by simpa using hfc, oddRuns] at hz
    have hrest := htags.2.2.2.2
    subst c
    have hh := path_tail_even_except rest a exception ha hrest (fun f hne hf => by
      have h := hruns f hne hf
      cases hb : charBit f b <;> simpa [hf, hb, oddRuns] using h)
    simp only [List.length_cons]
    omega
termination_by rest.length

/-- Long cycles on at most 21 vertices cannot provide five weighted nullity units. -/
theorem long_cycle_budget (components : List (Nat × Nat))
    (bounds : ∀ x ∈ components, 7 ≤ x.1 ∧ x.2 ≤ 2 ∧
      (x.1 % 2 = 1 → x.2 ≤ 1))
    (vertices : (components.map Prod.fst).sum ≤ 21) :
    (components.map Prod.snd).sum ≤ 4 := by
  have inventory (cs : List (Nat × Nat))
      (h : ∀ x ∈ cs, 7 ≤ x.1 ∧ x.2 ≤ 2 ∧ (x.1 % 2 = 1 → x.2 ≤ 1)) :
      ∃ ones twos : Nat, (cs.map Prod.snd).sum = ones + 2*twos ∧
        7*ones + 8*twos ≤ (cs.map Prod.fst).sum := by
    induction cs with
    | nil => exact ⟨0,0,by simp,by simp⟩
    | cons x cs ih =>
      obtain ⟨o,t,he,hv⟩ := ih (fun y hy => h y (List.Mem.tail _ hy))
      obtain ⟨hn,hd,hodd⟩ := h x (List.Mem.head _)
      simp only [List.map_cons,List.sum_cons]
      by_cases zero : x.2 = 0
      · exact ⟨o,t,by omega,by omega⟩
      by_cases one : x.2 = 1
      · exact ⟨o+1,t,by omega,by omega⟩
      exact ⟨o,t+1,by omega,by omega⟩
  obtain ⟨o,t,hs,hc⟩ := inventory components bounds
  omega

open Matmul4x4.Spec Algebra GlobalEndpointBudget EndpointStarBudget TaggedAdjacency

/-- The eight characters annihilating a nonzero tag. -/
def hyperplane (normal : Fin 16) :=
  (finList 16).filter (fun f => !charBit f normal)

private def visibleOn (characters : List (Fin 16)) (ts : List (Fin 16)) :=
  sumList (fun f => b2n (ts.any (charBit f))) characters

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem two_tag_even (normal a b : Fin 16) :
    visibleOn (hyperplane normal) [a,b] % 2 = 0 := by
  have check : (finList 16).all (fun g => (finList 16).all (fun a =>
      (finList 16).all (fun b => decide (visibleOn (hyperplane g) [a,b] % 2 = 0)))) =
      true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ check normal) a) b)

private theorem small_even (normal : Fin 16) (ts : List (Fin 16)) (bound : ts.length ≤ 2) :
    visibleOn (hyperplane normal) ts % 2 = 0 := by
  have zero (f : Fin 16) : charBit f 0 = false := by
    exact of_decide_eq_true (forall_fin_of_all (fun t => decide (charBit t 0 = false)) (by decide) f)
  cases ts with
  | nil =>
    simp [visibleOn, b2n, sumList_const]
  | cons a ts =>
    cases ts with
    | nil => simpa [visibleOn, zero] using two_tag_even normal a 0
    | cons b ts =>
      have hn : ts = [] := by
        cases ts with
        | nil => rfl
        | cons c cs => simp at bound
      subst ts
      exact two_tag_even normal a b

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem triple_odd (a b c : Fin 16) (full : weight [a,b,c] = 14) :
    ∃ normal : Fin 16, visibleOn (hyperplane normal) [a,b,c] = 7 := by
  have check : (finList 16).all (fun a => (finList 16).all (fun b =>
      (finList 16).all (fun c => !(weight [a,b,c] == 14) ||
        (finList 16).any (fun g => visibleOn (hyperplane g) [a,b,c] == 7)))) =
      true := by decide
  have h := forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _ check a) b) c
  simp only [full, beq_self_eq_true, Bool.not_true] at h
  obtain ⟨g, _, hg⟩ := List.any_eq_true.mp h
  exact ⟨g,beq_iff_eq.mp hg⟩

private theorem sum_even {α : Type} (xs : List α) (v : α → Nat)
    (even : ∀ x∈xs, v x % 2 = 0) : sumList v xs % 2 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := even x (List.Mem.head _)
    have ht := ih (fun y hy => even y (List.Mem.tail _ hy))
    simp only [sumList_cons]
    omega

private theorem single_odd {α : Type} (xs : List α) (v : α → Nat) (x : α)
    (mem : x∈xs) (nd : xs.Nodup) (odd : v x % 2 = 1)
    (even : ∀ y∈xs, y ≠ x → v y % 2 = 0) : sumList v xs % 2 = 1 := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with h | h
    · subst y
      have he := sum_even ys v (fun z hz => even z (List.Mem.tail _ hz) (fun e => no (e ▸ hz)))
      simp only [sumList_cons]
      omega
    · have he := even y (List.Mem.head _) (fun e => no (e ▸ h))
      have ho := ih h tail (fun z hz => even z (List.Mem.tail _ hz))
      simp only [sumList_cons]
      omega

variable [DecidableEq LinVec]

private theorem sum_swap_active (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (characters : List (Fin 16)) :
    sumList (fun f => (active rs f ks).length) characters =
      sumList (fun k => visibleOn characters (tags rs k)) ks := by
  simp only [active, active_filter ks _ nd, ←count_indicator, visibleOn, tags, swap characters ks]

/-- On the actual tagged slots, a bivalent direction list contributes even total
raw activity on each hyperplane. The endpoint tags retain multiplicity. -/
theorem physical_hyperplane_even (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (short : ∀ k∈ks, (tags rs k).length ≤ 2) (normal : Fin 16) :
    sumList (fun f => (active rs f ks).length) (hyperplane normal) % 2 = 0 := by
  rw [sum_swap_active rs ks nd]
  exact sum_even ks _ (fun k hk => small_even normal _ (short k hk))

/-- A single degree-three direction attaining its visibility ceiling forces an odd
raw active size on the exact operand list, even if selected slots cancel. -/
theorem physical_branch_odd (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (branch : LinVec) (mem : branch∈ks) (triple : (tags rs branch).length = 3)
    (full : weight (tags rs branch) = 14)
    (short : ∀ k∈ks, k ≠ branch → (tags rs k).length ≤ 2) :
    ∃ f : Fin 16, (active rs f ks).length % 2 = 1 := by
  have shape : ∃ a b c, tags rs branch = [a,b,c] := by
    cases ht : tags rs branch with
    | nil => simp [ht] at triple
    | cons a rest =>
      cases rest with
      | nil => simp [ht] at triple
      | cons b rest =>
        cases rest with
        | nil => simp [ht] at triple
        | cons c rest =>
          have hn : rest = [] := by
            cases rest with
            | nil => rfl
            | cons d rest => simp [ht] at triple
          subst rest
          exact ⟨a,b,c,rfl⟩
  obtain ⟨a,b,c,eq⟩ := shape
  obtain ⟨normal,hits⟩ := triple_odd a b c (eq ▸ full)
  have measured := single_odd ks (fun k => visibleOn (hyperplane normal) (tags rs k)) branch
    mem nd (by rw [eq,hits]) (fun k hk ne => small_even normal _ (short k hk ne))
  rw [←sum_swap_active rs ks nd] at measured
  apply Classical.byContradiction
  intro h
  have even (f : Fin 16) : (active rs f ks).length % 2 = 0 := by
    have no : (active rs f ks).length % 2 ≠ 1 := fun yes => h ⟨f,yes⟩
    omega
  have hm := sum_even (hyperplane normal) _ (fun f _ => even f)
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem separate (x y : Fin 16) (hy : y ≠ 0) (ne : x ≠ y) :
    ∃ normal, charBit x normal = false ∧ charBit y normal = true := by
  have check : (finList 16).all (fun a => (finList 16).all (fun b =>
      (b == 0 || a == b) || (finList 16).any (fun g => !charBit a g && charBit b g))) =
      true := by decide
  have h := forall_fin_of_all _ (forall_fin_of_all _ check x) y
  simp only [beq_iff_eq, Bool.or_eq_true, hy, ne, false_or] at h
  obtain ⟨g, _, hg⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
  exact ⟨g,hg⟩

/-- Two exceptional characters cannot be the only odd sizes of a bivalent
component. Take ks to be its distinct physical directions and keep all slots. -/
theorem physical_even_of_two (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (short : ∀ k∈ks, (tags rs k).length ≤ 2)
    (a b : Fin 16)
    (few : ∀ f, (active rs f ks).length % 2 = 1 → f = a ∨ f = b) :
    ∀ f, (active rs f ks).length % 2 = 0 := by
  intro f
  apply Classical.byContradiction
  intro hf
  have odd : (active rs f ks).length % 2 = 1 := by omega
  have nozero (c : Fin 16) (h : (active rs c ks).length % 2 = 1) : c ≠ 0 := by
    intro he
    subst c
    rw [PhysicalFrontierCuts.zero_active rs ks nd] at h
    contradiction
  have isolate (x y : Fin 16) (h : ∀ c, (active rs c ks).length % 2 = 1 → c = x ∨ c = y)
      (ox : (active rs x ks).length % 2 = 1) : False := by
    have choice : ∃ g, charBit x g = false ∧
        (y ≠ x → (active rs y ks).length % 2 = 1 → charBit y g = true) := by
      by_cases hy : (active rs y ks).length % 2 = 1
      · by_cases eq : y = x
        · have hz : charBit x 0 = false :=
            of_decide_eq_true (forall_fin_of_all (fun t => decide (charBit t 0 = false)) (by decide) x)
          exact ⟨0,hz,fun hn _ => (hn eq).elim⟩
        · obtain ⟨g,hx,hy⟩ := separate x y (nozero y hy) (Ne.symm eq)
          exact ⟨g,hx,fun _ _ => hy⟩
      · have hz : charBit x 0 = false :=
          of_decide_eq_true (forall_fin_of_all (fun t => decide (charBit t 0 = false)) (by decide) x)
        exact ⟨0,hz,fun _ ho => (hy ho).elim⟩
    obtain ⟨g,hx,hy⟩ := choice
    have member : x ∈ hyperplane g := by simp [hyperplane, mem_finList, hx]
    have nh : (hyperplane g).Nodup := (show (finList 16).Nodup by decide).filter _
    have ho := single_odd (hyperplane g) (fun c => (active rs c ks).length) x member nh ox (by
      intro c hc ne
      apply Classical.byContradiction
      intro he
      have odd : (active rs c ks).length % 2 = 1 := by omega
      have same := (h c odd).resolve_left ne
      subst c
      have hits := (List.mem_filter.mp hc).2
      simp [hy ne odd] at hits)
    have even := physical_hyperplane_even rs ks nd short g
    omega
  rcases few f odd with q | q
  · subst f
    exact isolate a b few odd
  · subst f
    exact isolate b a (fun c hc => (few c hc).symm) odd

end Matmul4x4.Proofs.ExceptionalParityPath
