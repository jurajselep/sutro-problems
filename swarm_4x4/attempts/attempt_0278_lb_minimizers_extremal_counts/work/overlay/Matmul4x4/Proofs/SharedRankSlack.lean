import Matmul4x4.Proofs.StrictIncidence
import Matmul4x4.Proofs.TaggedAdjacency
import Matmul4x4.Proofs.InversePairingCharacter

namespace Matmul4x4.Proofs.SharedRankSlack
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

/-- At the current (38,46) tuple every slot has a nonzero restricted tag, and no
two physical slots use the same unordered operands. The proof preserves the field
pencil on the very same operand directions after a slot is removed or merged. -/
theorem simple_nonzero_38_46 (rows : List Row) (ks : List LinVec)
    (hp : rows.length = 38) (hd : ks.length = 46)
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
theorem program_simple_nonzero_38_46 (p : Program) (hv : ValidMatmul4x4 p)
    (ks : List LinVec) (hd : ks.length = 46)
    (hp : (FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).length = 38)
    (cover : ∀ w ∈ FourUse.collectEssMulWedgesExact
      (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs, w.1 ∈ ks ∧ w.2 ∈ ks) :
    ∃ rows : List Row,
      rows.map (fun r => (r.u,r.v)) =
        FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      (∀ f, selected f rows = omegaMat4 (f16Mat f)) ∧
      (∀ r ∈ rows, r.tag ≠ 0) ∧ rows.Pairwise (fun a b => ¬ samePair a b) := by
  obtain ⟨_,_,_,m,c,hr,hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hm,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p hr hc)
  refine ⟨rs,hm,he,simple_nonzero_38_46 rs ks ?_ hd he ?_⟩
  · rw [← hm,List.length_map] at hp
    exact hp
  · intro r hr
    apply cover (r.u,r.v)
    rw [← hm]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩

open SharedImageLeaf InverseLeaf in
/-- With a rank-32 image certificate, the pullback of the target inverse agrees
with the inverse adjacency pairing on the entire image. The dimension of the
ambient physical coordinate space is arbitrary. -/
theorem inverse_pair_on_image {n : Nat} (M : Matrix n n) (X : Matrix 32 n)
    (inv : QuadForm) (code : Cube n → Cube 32)
    (symmetric : transpose M = M)
    (hc : ∀ u v, code (act M u) = code (act M v) → act M u = act M v)
    (right : ∀ v, act X (act M (act (transpose X) (applyForm inv v))) = v)
    (a b : Cube n) :
    dot (act M a) (act (transpose X) (applyForm inv (act X (act M b)))) =
      dot a (act M b) := by
  let z := act (transpose X) (applyForm inv (act X (act M b)))
  have adjoint : dot a (act M z) = dot (act M a) z := by
    calc
      _ = dot a (act (transpose M) z) := by rw [symmetric]
      _ = _ := dot_act _ _ _
  change dot (act M a) z = _
  rw [← adjoint]
  congr 1
  exact image_identity (act M) (act X) (act (transpose X)) (applyForm inv) code hc right b

open SharedImageLeaf TaggedAdjacency InverseLeaf in
private theorem right_character [DecidableEq LinVec] (rs : List Row) (ks : List LinVec)
    (f : Fin 16) (hf : 0 < f.val)
    (he : selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks) (v : LinVec) :
    act (directions ks) (act (adjacency ks f rs)
      (act (transpose (directions ks)) (applyForm (invForm f) v))) = v := by
  rw [act_mul (adjacency ks f rs), act_mul (directions ks), factorization rs f ks, he]
  · change applyForm (omegaMat4 (f16Mat f)) (applyForm (invForm f) v) = v
    rw [← form_eq]
    exact apply_inverse f hf v
  · exact fun r hr _ => cover r hr

open SharedImageLeaf TaggedAdjacency InverseLeaf in
/-- The same list of direction columns instantiates this equation for every
nonzero character whose adjacency image can be encoded by 32 bits. -/
theorem tagged_inverse_pair [DecidableEq LinVec] (rs : List Row) (ks : List LinVec) (f : Fin 16)
    (hf : 0 < f.val)
    (he : selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks)
    (code : Cube ks.length → Cube 32)
    (hc : ∀ u v, code (act (adjacency ks f rs) u) = code (act (adjacency ks f rs) v) →
      act (adjacency ks f rs) u = act (adjacency ks f rs) v)
    (a b : Cube ks.length) :
    dot (act (adjacency ks f rs) a)
      (act (transpose (directions ks))
        (applyForm (invForm f) (act (directions ks) (act (adjacency ks f rs) b)))) =
      dot a (act (adjacency ks f rs) b) := by
  apply inverse_pair_on_image _ _ _ code _ hc _ a b
  · funext i j
    exact TaggedAdjacency.symmetric ks f rs j i
  · exact right_character rs ks f hf he cover

open SharedImageLeaf TaggedAdjacency InverseLeaf in
/-- The image criterion for the physical leaf row works at any active support
size, as long as the adjacency image has a 32-bit code. -/
theorem tagged_leaf_on_image [DecidableEq LinVec] (rs : List Row) (ks : List LinVec)
    (f : Fin 16) (hf : 0 < f.val)
    (he : selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks)
    (code : Cube ks.length → Cube 32)
    (hc : ∀ a b, code (act (adjacency ks f rs) a) = code (act (adjacency ks f rs) b) →
      act (adjacency ks f rs) a = act (adjacency ks f rs) b)
    (x y : LinVec) (hx : x ∈ ks) (hy : y ∈ ks)
    (row : ∀ k, adjacency ks f rs (index ks x hx) k = (index ks y hy == k))
    (lift : ∃ a, act (adjacency ks f rs) a = position ks x) :
    pairing y (applyForm (invForm f) x) = true := by
  obtain ⟨a, ha⟩ := lift
  have hi := image_identity (act (adjacency ks f rs)) (act (directions ks))
    (act (transpose (directions ks))) (applyForm (invForm f)) code hc
    (right_character rs ks f hf he cover) a
  rw [ha, recover_direction ks x hx] at hi
  have bit := congrFun hi (index ks x hx)
  rw [act_unit_row _ _ _ _ row, position_index] at bit
  change pairing (fun i => directions ks i (index ks y hy)) (applyForm (invForm f) x) =
    decide (x = x) at bit
  rw [direction_index] at bit
  simpa using bit

/-- The common-image leaf cuts leave at most two units of binary nullity.
The first input sums active nullity over all fifteen characters. -/
theorem rank_slack (H B F nullity : Nat)
    (budget : nullity + 2*H + 2*B ≤ 8)
    (failure : F ≤ (2+B)*nullity)
    (leaf : (16+B)*(2-H) ≤ F)
    (two : H=2 → 224 ≤ 6*(30-B)+B+4*F)
    (three : H=3 → 32 ≤ 30-B+F) :
    B=0 ∧ ((H=3 ∧ 1 ≤ nullity ∧ nullity ≤ 2) ∨ (H=4 ∧ nullity=0)) := by
  have hb : B=0 ∨ B=1 ∨ B=2 ∨ B=3 ∨ B=4 := by omega
  have hh : H=0 ∨ H=1 ∨ H=2 ∨ H=3 ∨ H=4 := by omega
  rcases hb with rfl|rfl|rfl|rfl|rfl <;>
    rcases hh with rfl|rfl|rfl|rfl|rfl <;>
    simp at budget failure leaf two three ⊢ <;> omega

/-- Four linear and six square-free quadratic monomials in the character bits. -/
private def monomial (f : Fin 16) (i : Fin 10) : Bool :=
  if i.val < 4 then f.val.testBit i.val
  else
    let (a,b) := ([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] : List (Nat × Nat))[i.val-4]!
    f.val.testBit a && f.val.testBit b

private def evalQuadratic (code : BitVec 10) (f : Fin 16) : Bool :=
  parity (finList 10) (fun i => code.getLsbD i.val && monomial f i)

private def starCode (t u : Fin 16) : BitVec 10 :=
  BitVec.ofNat 10 ((t.val ^^^ u.val ^^^ (t.val &&& u.val)) +
    (([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] : List (Nat × Nat)).zipIdx.foldl
      (fun n ((a,b),i) => n + if
        bxor (t.val.testBit a && u.val.testBit b) (t.val.testBit b && u.val.testBit a)
        then 2^(i+4) else 0) 0))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem eval_star (t u f : Fin 16) :
    evalQuadratic (starCode t u) f = (charBit f t || charBit f u) := by
  decide +revert

private theorem eval_zero (f : Fin 16) : evalQuadratic 0 f = false := by
  simp [evalQuadratic]

private theorem eval_xor (c d : BitVec 10) (f : Fin 16) :
    evalQuadratic (c ^^^ d) f = bxor (evalQuadratic c f) (evalQuadratic d f) := by
  unfold evalQuadratic
  rw [← parity_xor]
  apply parity_congr
  intro i _
  rw [BitVec.getLsbD_xor]
  cases c.getLsbD i.val <;> cases d.getLsbD i.val <;> cases monomial f i <;> rfl

/-- A leaf uses a zero second tag, and an inactive vertex uses two zero tags.
The parity of active vertices is the sum of the ORs of their two tag bits. -/
def oddSupport (stars : List (Fin 16 × Fin 16)) (f : Fin 16) : Bool :=
  parity stars (fun s => charBit f s.1 || charBit f s.2)

private def supportCode : List (Fin 16 × Fin 16) → BitVec 10
  | [] => 0
  | (t,u)::rest => starCode t u ^^^ supportCode rest

private theorem support_code (stars : List (Fin 16 × Fin 16)) (f : Fin 16) :
    evalQuadratic (supportCode stars) f = oddSupport stars f := by
  induction stars with
  | nil => exact eval_zero f
  | cons s rest ih =>
    obtain ⟨t,u⟩ := s
    simp [supportCode, eval_xor, eval_star, ih, oddSupport]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem quadratic_weight (c : Fin 1024) :
    c = 0 ∨ 4 ≤ ((finList 16).filter (evalQuadratic (BitVec.ofFin c))).length := by
  decide +revert

/-- Any component with at most two odd-support characters has even support
in every character. The weight bound itself is checked over all 1024 codes. -/
theorem support_even_of_few (stars : List (Fin 16 × Fin 16))
    (few : ((finList 16).filter (oddSupport stars)).length ≤ 2) (f : Fin 16) :
    oddSupport stars f = false := by
  let c := (supportCode stars).toFin
  have hc : BitVec.ofFin c = supportCode stars := BitVec.ofFin_toFin _
  rcases quadratic_weight c with zero | weight
  · rw [← support_code, ← hc, zero]
    exact eval_zero f
  · rw [hc, funext (support_code stars)] at weight
    omega

private theorem parity_filter_mod_two {α : Type} (test : α → Bool) (xs : List α) :
    (parity xs test).toNat = (xs.filter test).length % 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : test x <;> cases hp : parity xs test <;>
      simp [parity_cons, h, hp, bxor] at ih ⊢ <;> omega

def supportSize (stars : List (Fin 16 × Fin 16)) (f : Fin 16) : Nat :=
  (stars.filter (fun s => charBit f s.1 || charBit f s.2)).length

private theorem count_le_sum {α : Type} (xs : List α) (test : α → Bool) (n : α → Nat)
    (h : ∀ x ∈ xs, test x = true → 1 ≤ n x) :
    (xs.filter test).length ≤ (xs.map n).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => h y (List.Mem.tail _ hy))
    cases ht : test x with
    | false => simp [ht]; omega
    | true =>
      have head := h x List.mem_cons_self ht
      simp [ht]
      omega

/-- If all adjacency ranks on this component are even and its active nullity
sums to at most two, the active nullities themselves are even. -/
theorem even_component_nullity (stars : List (Fin 16 × Fin 16))
    (rank nullity : Fin 16 → Nat)
    (split : ∀ f, supportSize stars f = rank f + nullity f)
    (rankEven : ∀ f, rank f % 2 = 0)
    (budget : ((finList 16).map nullity).sum ≤ 2) (f : Fin 16) :
    nullity f % 2 = 0 := by
  have parity_eq (g : Fin 16) :
      (oddSupport stars g).toNat = supportSize stars g % 2 := parity_filter_mod_two _ _
  have charge (g : Fin 16) (_ : g ∈ finList 16) (odd : oddSupport stars g = true) :
      1 ≤ nullity g := by
    have hp := parity_eq g
    rw [odd, split, Nat.add_mod, rankEven] at hp
    simp at hp
    omega
  have few := Nat.le_trans (count_le_sum _ _ _ charge) budget
  have hp := parity_eq f
  rw [support_even_of_few stars few f, split, Nat.add_mod, rankEven] at hp
  simpa using hp.symm

/-- Flatten the component-character nullities. If they are even and sum to
at most two, at most one member of the flattened list is positive. -/
theorem single_positive_nullity (xs : List Nat)
    (even : ∀ n ∈ xs, n % 2 = 0) (budget : xs.sum ≤ 2) :
    (xs.filter (fun n => 0 < n)).length ≤ 1 := by
  induction xs with
  | nil => simp
  | cons n xs ih =>
    have tail : xs.sum ≤ 2 := by simp at budget; omega
    have prev := ih (fun y hy => even y (List.Mem.tail _ hy)) tail
    by_cases zero : n = 0
    · simpa [zero] using prev
    · have hn := even n List.mem_cons_self
      have head : 2 ≤ n := by omega
      have sumZero : xs.sum = 0 := by simp at budget; omega
      have count := count_le_sum xs (fun k => decide (0 < k)) id
        (fun k _ hk => of_decide_eq_true hk)
      rw [List.map_id, sumZero] at count
      have positive : 0 < n := by omega
      rw [List.filter_cons, ite_eq_left (by simpa using positive), List.length_cons]
      omega

/-- A 4- or 6-cycle loses at most one entirely inactive character from its
paired pattern certificate when it contains the exception. -/
theorem cycle_charge (vertices defect loss exception : Nat)
    (size : 4 ≤ vertices) (bounded : defect ≤ 2)
    (odd : vertices % 2 = 1 → defect ≤ 1)
    (four : vertices = 4 → defect = 2 → 6 ≤ loss + 2*exception)
    (six : vertices = 6 → defect = 2 → 2 ≤ loss + 2*exception) :
    30*defect ≤ 9*vertices + 4*loss + 8*exception := by
  by_cases h4 : vertices = 4
  · by_cases hδ : defect = 2
    · have := four h4 hδ
      omega
    · omega
  by_cases h6 : vertices = 6
  · by_cases hδ : defect = 2
    · have := six h6 hδ
      omega
    · omega
  by_cases hv : vertices % 2 = 1
  · have := odd hv
    omega
  · omega

/-- The sole exception can be spent on either an even-edge path or on a cycle.
Eight paths use sixteen vertices before charging the longer path. -/
theorem component_ceiling (cycleVertices evenPaths cycleExceptions
    pathDefect cycleDefect totalLoss : Nat)
    (vertices : cycleVertices + 16 + evenPaths ≤ 46)
    (exceptions : evenPaths + cycleExceptions ≤ 1)
    (paths : pathDefect ≤ evenPaths)
    (cycles : 30*cycleDefect ≤ 9*cycleVertices + 4*totalLoss + 8*cycleExceptions) :
    30*(pathDefect + cycleDefect) ≤ 291 + 4*totalLoss := by
  omega

/-- Total rank loss allowed by the field specialization exceeds the component
ceiling even after spending the single exception on an even-edge path. -/
theorem weighted_38_46 (defect totalLoss : Nat)
    (hcomponent : 30*defect ≤ 291 + 4*totalLoss)
    (hprojection : 840 + 2*totalLoss ≤ 15*(46 + defect)) : False := by
  omega

end Matmul4x4.Proofs.SharedRankSlack
