import Matmul4x4.Proofs.ParitySupport
import Matmul4x4.Proofs.StrictIncidence
import Matmul4x4.Proofs.TaggedAdjacency

namespace Matmul4x4.Proofs.ParityComponentBudget
open Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection

/-- Two slots belong to the same undirected pair even if their operands are reversed. -/
def samePair (a b : Row) : Prop :=
  (a.u = b.u ∧ a.v = b.v) ∨ (a.u = b.v ∧ a.v = b.u)

private def xorTag (a b : Fin 16) : Fin 16 :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 4) a.isLt b.isLt⟩

private theorem xor_character (f a b : Fin 16) :
    charBit f (xorTag a b) = bxor (charBit f a) (charBit f b) := by
  have h : (finList 16).all (fun f => (finList 16).all (fun a =>
    (finList 16).all (fun b => decide
      (charBit f (xorTag a b) = bxor (charBit f a) (charBit f b))))) = true := by decide
  exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _ h f) a) b)

private theorem zero_character (f : Fin 16) : charBit f 0 = false := by decide +revert

private theorem wedge_of_pair {a b : Row} (h : samePair a b) :
    wedge a.u a.v = wedge b.u b.v := by
  rcases h with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · rw [hu,hv]
  · rw [hu,hv]
    funext i j
    simp only [wedge, Bool.and_comm (b.v i), Bool.and_comm (b.v j), bxor_comm]

private theorem selected_perm (f : Fin 16) {xs ys : List Row} (h : xs.Perm ys) :
    selected f xs = selected f ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [selected, ih]
  | swap a b rest =>
    cases ha : charBit f a.tag <;> cases hb : charBit f b.tag <;>
      simp only [selected, ha, hb, ite_true, Bool.false_eq_true, ite_false]
    funext i j
    exact bxor_left_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem selected_prefix (f : Fin 16) (pre : List Row) {xs ys : List Row}
    (h : selected f xs = selected f ys) : selected f (pre ++ xs) = selected f (pre ++ ys) := by
  induction pre with
  | nil => exact h
  | cons a pre ih => simp [selected, ih]

private theorem selected_merge (f : Fin 16) {a b : Row} (h : samePair a b) (tail : List Row) :
    selected f (a :: b :: tail) = selected f ({a with tag := xorTag a.tag b.tag} :: tail) := by
  have w := (wedge_of_pair h).symm
  simp only [selected, xor_character, w]
  cases charBit f a.tag <;> cases charBit f b.tag <;> try rfl
  funext i j
  change bxor (wedge a.u a.v i j) (bxor (wedge a.u a.v i j) (selected f tail i j)) = _
  simp [← bxor_assoc, bxor_self, false_bxor]

private theorem shorten_parallel (rows : List Row) (h : ¬ rows.Pairwise (fun a b => ¬ samePair a b)) :
    ∃ shorter : List Row, shorter.length + 1 = rows.length ∧
      (∀ r ∈ shorter, ∃ s ∈ rows, r.u = s.u ∧ r.v = s.v) ∧
      ∀ f, selected f shorter = selected f rows := by
  classical
  induction rows with
  | nil => simp at h
  | cons a tail ih =>
    by_cases htail : tail.Pairwise (fun a b => ¬ samePair a b)
    · have hit : ∃ b ∈ tail, samePair a b := by
        apply Classical.byContradiction
        intro miss
        exact h (List.pairwise_cons.mpr ⟨fun b hb hp => miss ⟨b,hb,hp⟩,htail⟩)
      obtain ⟨b,hb,hpair⟩ := hit
      obtain ⟨pre,post,rfl⟩ := List.append_of_mem hb
      let m : Row := {a with tag := xorTag a.tag b.tag}
      refine ⟨m :: (pre ++ post), by simp; omega, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨a,List.mem_cons_self, rfl,rfl⟩
        · refine ⟨r,List.Mem.tail _ ?_,rfl,rfl⟩
          rcases List.mem_append.mp hr with hpre | hpost
          · exact List.mem_append_left _ hpre
          · exact List.mem_append_right _ (List.Mem.tail _ hpost)
      · intro f
        exact (selected_merge f hpair _).symm.trans
          (selected_perm f (List.Perm.cons a List.perm_middle)).symm
    · obtain ⟨ts,hlen,hs,he⟩ := ih htail
      refine ⟨a :: ts, by simp; omega, ?_, fun f => selected_prefix f [a] (he f)⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨r,List.mem_cons_self,rfl,rfl⟩
      · obtain ⟨s,hs,hu,hv⟩ := hs r hr
        exact ⟨s,List.Mem.tail _ hs,hu,hv⟩

/-- With an incidence budget of 122 every slot has a nonzero restricted tag, and no
two physical slots use the same unordered operands. The proof preserves the field
pencil on the very same operand directions after a slot is removed or merged. -/
theorem simple_nonzero_tight (rows : List Row) (ks : List LinVec)
    (hp : rows.length ≤ ks.length) (hd : ks.length + 2 * rows.length ≤ 122)
    (he : ∀ f, selected f rows = omegaMat4 (f16Mat f))
    (cover : ∀ r ∈ rows, r.u ∈ ks ∧ r.v ∈ ks) :
    (∀ r ∈ rows, r.tag ≠ 0) ∧ rows.Pairwise (fun a b => ¬ samePair a b) := by
  classical
  have impossible (shorter : List Row) (len : shorter.length + 1 = rows.length)
      (equiv : ∀ f, selected f shorter = selected f rows)
      (sub : ∀ r ∈ shorter, ∃ s ∈ rows, r.u = s.u ∧ r.v = s.v) : False := by
    have cov (r : Row) (hr : r ∈ shorter) : r.u ∈ ks ∧ r.v ∈ ks := by
      obtain ⟨s,hs,hu,hv⟩ := sub r hr
      simpa only [hu,hv] using cover s hs
    have bound := StrictIncidence.strict_tagged_cover shorter ks
      (fun f => (equiv f).trans (he f)) cov (by omega)
    omega
  constructor
  · intro r hr hz
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem hr
    apply impossible (pre ++ post) (by simp; omega)
    · intro f
      apply selected_prefix
      simp [selected, hz, zero_character]
    · intro s hs
      refine ⟨s,?_ ,rfl,rfl⟩
      rcases List.mem_append.mp hs with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.Mem.tail _ h)
  · apply Classical.byContradiction
    intro h
    obtain ⟨ts,hl,hs,hsel⟩ := shorten_parallel rows h
    exact impossible ts hl hsel hs

/-- Extract the conclusion on the ordered exact product list of a valid program. -/
theorem program_simple_nonzero_tight (p : Program) (hv : ValidMatmul4x4 p)
    (ks : List LinVec)
    (hp : (FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).length ≤ ks.length)
    (hd : ks.length + 2 * (FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).length ≤ 122)
    (cover : ∀ w ∈ FourUse.collectEssMulWedgesExact
      (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs, w.1 ∈ ks ∧ w.2 ∈ ks) :
    ∃ rows : List Row,
      rows.map (fun r => (r.u,r.v)) =
        FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      (∀ f, selected f rows = omegaMat4 (f16Mat f)) ∧
      (∀ r ∈ rows, r.tag ≠ 0) ∧ rows.Pairwise (fun a b => ¬ samePair a b) := by
  obtain ⟨_,_,_,m,c,hr,hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hm,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p hr hc)
  rw [← hm,List.length_map] at hp hd
  refine ⟨rs,hm,he,simple_nonzero_tight rs ks hp hd he ?_⟩
  intro r hr
  apply cover (r.u,r.v)
  rw [← hm]
  exact List.mem_map.mpr ⟨r,hr,rfl⟩

open SharedImageLeaf TaggedAdjacency in
/-- A paired active run gives an actual kernel vector. Each step consists of
two slots meeting at an unmarked midpoint. This applies to an even-edge run
and to a cycle whose successive edge pairs have equal selection bits. -/
theorem paired_slots_kernel [DecidableEq LinVec] (ks : List LinVec) (f : Fin 16)
    (rows rest : List Row) (steps : List (Row × Row)) (z : Cube ks.length)
    (order : rows.Perm (steps.flatMap (fun ab => [ab.1,ab.2]) ++ rest))
    (paired : ∀ ab ∈ steps, ab.1.v = ab.2.u ∧
      charBit f ab.1.tag = charBit f ab.2.tag ∧
      readDirection ks z ab.1.v = false ∧
      readDirection ks z ab.1.u = readDirection ks z ab.2.v)
    (off : ∀ r ∈ rest, charBit f r.tag = true →
      readDirection ks z r.u = false ∧ readDirection ks z r.v = false) :
    act (adjacency ks f rows) z = fun _ => false := by
  funext i
  rw [act_on_slots]
  let val := fun r : Row => charBit f r.tag &&
    bxor (position ks r.u i && readDirection ks z r.v)
      (position ks r.v i && readDirection ks z r.u)
  change parity rows val = false
  have perm {xs ys : List Row} (h : xs.Perm ys) : parity xs val = parity ys val := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp only [parity_cons, bxor_left_comm]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rw [perm order]
  clear order
  have hrest : parity rest val = false := by
    rw [← parity_false rest]
    apply parity_congr
    intro r hr
    cases lit : charBit f r.tag
    · simp [val,lit]
    · obtain ⟨hu,hv⟩ := off r hr lit
      simp [val,lit,hu,hv,false_bxor]
  induction steps with
  | nil => exact hrest
  | cons ab steps ih =>
    obtain ⟨mid,lit,blank,same⟩ := paired ab (List.mem_cons_self)
    have eq : val ab.1 = val ab.2 := by
      have blank' := mid ▸ blank
      simp [val,blank',lit,same,mid,false_bxor,bxor_false]
    change bxor (val ab.1) (bxor (val ab.2) (parity
      (steps.flatMap (fun ab => [ab.1,ab.2]) ++ rest) val)) = false
    rw [ih (fun ab hb => paired ab (List.Mem.tail _ hb)), eq, bxor_false, bxor_self]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
/-- At least three nonzero characters select equal bits on each of two
successive edge pairs, regardless of the four restricted tags. -/
theorem four_cycle_pair_count (a b c d : Fin 16) :
    3 ≤ ((finList 16).filter (fun f => (f != 0) &&
      (charBit f a == charBit f b) && (charBit f c == charBit f d))).length := by
  let count (u v : Fin 16) := ((finList 16).filter (fun f => (f != 0) &&
    !charBit f u && !charBit f v)).length
  have h : ∀ u v, 3 ≤ count u v := by decide +revert
  have eq : ((finList 16).filter (fun f => (f != 0) &&
      (charBit f a == charBit f b) && (charBit f c == charBit f d))).length =
      count (xorTag a b) (xorTag c d) := by
    congr 1
    apply List.filter_congr
    intro f _
    simp only [xor_character]
    cases f == 0 <;> cases charBit f a <;> cases charBit f b <;>
      cases charBit f c <;> cases charBit f d <;> rfl
  rw [eq]
  exact h _ _

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
/-- At least one nonzero character selects equal bits on each of three
successive edge pairs, regardless of the six restricted tags. -/
theorem six_cycle_pair_count (a b c d e g : Fin 16) :
    ∃ f : Fin 16, f ≠ 0 ∧ charBit f a = charBit f b ∧
      charBit f c = charBit f d ∧ charBit f e = charBit f g := by
  let test (u v w f : Fin 16) := (f != 0) && !charBit f u && !charBit f v && !charBit f w
  have h : (finList 16).all (fun u => (finList 16).all (fun v => (finList 16).all (fun w =>
      (finList 16).any (test u v w)))) = true := by decide
  obtain ⟨f,_,hf⟩ := List.any_eq_true.mp
    (forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _ h (xorTag a b)) (xorTag c d))
      (xorTag e g))
  simp only [test, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', xor_character] at hf
  have equal (x y : Bool) (h : bxor x y = false) : x = y := by
    cases x <;> cases y <;> first | rfl | contradiction
  exact ⟨f,hf.1.1.1,equal _ _ hf.1.1.2,equal _ _ hf.1.2,equal _ _ hf.2⟩

/-- Rank-major cuts spend the entire excess at the (37,48) tuple. The input
nullity is summed only on rank-32 characters. -/
theorem rank_slack (H B F nullity : Nat)
    (budget : nullity + 2*H + 2*B ≤ 8)
    (failure : F ≤ (2+B)*nullity)
    (leaf : (22+B)*(2-H) ≤ F)
    (two : H=2 → 224 ≤ 6*(26-B)+B+4*F)
    (three : H=3 → 32 ≤ 26-B+F) :
    H=4 ∧ B=0 ∧ nullity=0 := by
  have hb : B=0 ∨ B=1 ∨ B=2 ∨ B=3 ∨ B=4 := by omega
  have hh : H=0 ∨ H=1 ∨ H=2 ∨ H=3 ∨ H=4 := by omega
  rcases hb with rfl|rfl|rfl|rfl|rfl <;>
    rcases hh with rfl|rfl|rfl|rfl|rfl <;>
    simp at budget failure leaf two three ⊢ <;> omega

/-- Sum the weighted cycle inequality after the path components have spent
two vertices each and contribute zero weighted defect. -/
theorem weighted_37_48 (cycleVertices defect totalLoss : Nat)
    (hcycles : cycleVertices ≤ 26)
    (hcomponent : 30*defect ≤ 9*cycleVertices + 4*totalLoss)
    (hprojection : 840 + 2*totalLoss ≤ 15*(48 + defect)) : False := by
  omega

end Matmul4x4.Proofs.ParityComponentBudget
