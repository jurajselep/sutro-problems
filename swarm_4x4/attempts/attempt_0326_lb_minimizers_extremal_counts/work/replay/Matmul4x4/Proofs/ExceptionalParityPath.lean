import Matmul4x4.Proofs.ParitySupport
import Matmul4x4.Proofs.TaggedAdjacency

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

open Matmul4x4.Spec Algebra TaggedAdjacency

variable [DecidableEq LinVec]

/-- A zero restricted tag consumes a physical slot and contributes no character adjacency. -/
theorem zero_slot (ks : List LinVec) (f : Fin 16) (r : Row) (rest : List Row)
    (zero : r.tag = 0) :
    adjacency ks f (r::rest) = adjacency ks f rest := by
  have off : charBit f 0 = false :=
    of_decide_eq_true (forall_fin_of_all (fun t => decide (charBit t 0 = false)) (by decide) f)
  simp [adjacency,zero,off]

/-- Two selected occurrences of the same unordered pair cancel even if their
physical operand order differs. -/
theorem cancel_pair (ks : List LinVec) (f : Fin 16) (r s : Row) (rest : List Row)
    (rOn : charBit f r.tag = true) (sOn : charBit f s.tag = true)
    (same : (r.u = s.u ∧ r.v = s.v) ∨ (r.u = s.v ∧ r.v = s.u)) :
    adjacency ks f (r::s::rest) = adjacency ks f rest := by
  have identical : edge ks r.u r.v = edge ks s.u s.v := by
    rcases same with ⟨u,v⟩ | ⟨u,v⟩
    · rw [u,v]
    · rw [u,v]
      funext i j
      change bxor _ _ = bxor _ _
      exact bxor_comm _ _
  simp only [adjacency,rOn,sOn,ite_true,identical]
  funext i j
  change bxor _ (bxor _ _) = _
  rw [←bxor_assoc,bxor_self,false_bxor]

end Matmul4x4.Proofs.ExceptionalParityPath
