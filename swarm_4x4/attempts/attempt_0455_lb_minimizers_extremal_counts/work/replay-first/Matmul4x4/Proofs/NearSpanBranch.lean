import Matmul4x4.Proofs.PhysicalBranchTotals

namespace Matmul4x4.Proofs.NearSpanBranch
open Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection
open TaggedAdjacency EndpointStarBudget GlobalEndpointBudget PhysicalCharacterBudget
open LocalBranch (plus)

private theorem xor_table : (finList 16).all (fun a => (finList 16).all (fun b =>
    (finList 16).all (fun t =>
      decide (charBit (plus a b) t = bxor (charBit a t) (charBit b t))))) = true := by
  set_option maxRecDepth 16384 in
  set_option maxHeartbeats 3000000 in decide

private theorem xor_bit (a b t : F) :
    charBit (plus a b) t = bxor (charBit a t) (charBit b t) :=
  of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ xor_table a) b) t)

private def pack (a b c d : Bool) : F :=
  ⟨a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat,
    by cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

private def word (a b c d f : F) :=
  pack (charBit f a) (charBit f b) (charBit f c) (charBit f d)

private theorem pack_add (a b c d e f g h : Bool) :
    pack (bxor a e) (bxor b f) (bxor c g) (bxor d h) = plus (pack a b c d) (pack e f g h) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
  cases e <;> cases f <;> cases g <;> cases h <;> rfl

private theorem word_add (a b c d f g : F) :
    word a b c d (plus f g) = plus (word a b c d f) (word a b c d g) := by
  simp only [word, xor_bit, pack_add]

private theorem word_zero (a b c d : F) : word a b c d 0 = 0 := by
  have off : ∀ t : F, charBit 0 t = false := by decide
  simp only [word, off]
  rfl

private theorem signals (a b c d : Bool) :
    ([a,b,c,d].filter id).length - 2 =
      b2n ([7,11,13,14,15].contains (pack a b c d)) + b2n (pack a b c d == 15) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem pack_eq (a b c d e f g h : Bool)
    (eq : pack a b c d = pack e f g h) : a=e ∧ b=f ∧ c=g ∧ d=h := by
  cases a <;> cases b <;> cases c <;> cases d <;>
  cases e <;> cases f <;> cases g <;> cases h <;> revert eq <;> decide

private theorem word_inj (a b c d : F)
    (rk : ∀ f : F, 0<f.val → [a,b,c,d].any (charBit f)=true)
    (f g : F) (eq : word a b c d f = word a b c d g) : f=g := by
  have ⟨ha,hb,hc,hd⟩ := pack_eq _ _ _ _ _ _ _ _ eq
  have eqzero : (plus f g).val = 0 ↔ f=g := by
    have table : (finList 16).all (fun x => (finList 16).all (fun y =>
      decide ((plus x y).val=0 ↔ x=y))) = true := by decide
    exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ table f) g)
  apply Classical.byContradiction
  intro ne
  have pos : 0 < (plus f g).val := Nat.pos_of_ne_zero (fun h => ne (eqzero.mp h))
  have seen := rk _ pos
  simp [xor_bit, ha, hb, hc, hd, bxor_self] at seen

/-- All binary sums of a list of generators. Redundant generators are allowed. -/
def span : List F → List F
  | [] => [0]
  | g :: gs => span gs ++ (span gs).map (plus g)

/-- Greedily retain a generator only when the current span misses it. -/
def generators : List F → List F
  | [] => []
  | f :: fs =>
    let gs := generators fs
    if (span gs).contains f then gs else f :: gs

private theorem span_zero (gs : List F) : 0 ∈ span gs := by
  induction gs with
  | nil => simp [span]
  | cons g gs ih => exact List.mem_append_left _ ih

private theorem plus_zero (f : F) : plus f 0 = f := by
  apply Fin.ext
  simp [plus, Nat.mod_eq_of_lt f.isLt]

theorem generators_cover (fs : List F) : fs ⊆ span (generators fs) := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [generators]
    split
    · rename_i present
      intro g hg
      rcases List.mem_cons.mp hg with rfl | rest
      · exact List.contains_iff_mem.mp present
      · exact ih rest
    · intro g hg
      rw [span]
      rcases List.mem_cons.mp hg with rfl | rest
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨0, span_zero _, plus_zero _⟩)
      · exact List.mem_append_left _ (ih rest)

private theorem word_span (a b c d : F) (gs : List F) :
    (span gs).map (word a b c d) = span (gs.map (word a b c d)) := by
  induction gs with
  | nil => simp [span, word_zero]
  | cons g gs ih =>
    simp [span, List.map_map, Function.comp_def, word_add, ← ih]

private def positive (support : List F) (allowFull : Bool) :=
  ([7,11,13,14,15] : List F).filter
    (fun w => support.contains w && (allowFull || w != 15))

private def census (gs : List F) : Bool :=
  (positive (span gs) false).length ≤ gs.length &&
  (positive (span gs) true).length ≤ gs.length

private theorem census0 : census [] = true := by decide
private theorem census1 : (finList 16).all (fun a => census [a]) = true := by decide
private theorem census2 : (finList 16).all (fun a => (finList 16).all (fun b =>
    census [a,b])) = true := by decide
private theorem census3 : (finList 16).all (fun a => (finList 16).all (fun b =>
    (finList 16).all (fun c => census [a,b,c]))) = true := by
  set_option maxRecDepth 16384 in
  set_option maxHeartbeats 3000000 in decide

private theorem positive_span (gs : List F) (short : gs.length ≤ 3) (full : Bool) :
    (positive (span gs) full).length ≤ gs.length := by
  have h : census gs = true := by
    match gs with
    | [] => exact census0
    | [a] => exact forall_fin_of_all _ census1 a
    | [a,b] => exact forall_fin_of_all _ (forall_fin_of_all _ census2 a) b
    | [a,b,c] => exact forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _ census3 a) b) c
    | _::_::_::_::_ => simp at short
  simp only [census, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  cases full
  · exact h.1
  · exact h.2

private theorem indicator_cap (fs : List F) (nd : fs.Nodup) (w : F → F)
    (inj : ∀ f g, w f = w g → f=g)
    (p : F → Bool) (ws : List F) (sub : ∀ f∈fs, p f=true → w f ∈ ws) :
    sumList (fun f => b2n (p f)) fs ≤ ws.length := by
  rw [count_indicator]
  let xs := fs.filter p
  have nx : xs.Nodup := List.filter_sublist.nodup nd
  have nm : (xs.map w).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact nx.imp (fun ne eq => ne (inj _ _ eq))
  have short := nm.length_le_of_subset (l₂ := ws) (by
    intro x hx
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
    exact sub f (List.mem_filter.mp hf).1 (List.mem_filter.mp hf).2)
  simpa only [List.length_map] using short

private theorem four_supported (a b c d : F) (fs support : List F) (nd : fs.Nodup)
    (rk : ∀ f : F, 0 < f.val → [a,b,c,d].any (charBit f) = true)
    (cover : ∀ f ∈ fs, word a b c d f ∈ support) :
    let full := fs.any (fun f => (([a,b,c,d].filter (charBit f)).length == 4))
    sumList (fun f => ([a,b,c,d].filter (charBit f)).length - 2) fs ≤
      (positive support full).length + b2n full := by
    let w := word a b c d
    let hit := fun f => ([7,11,13,14,15] : List F).contains (w f)
    let full := fun f => w f == 15
    have units (f : F) : ([a,b,c,d].filter (charBit f)).length - 2 =
        b2n (hit f) + b2n (full f) := by
      have same : ([charBit f a,charBit f b,charBit f c,charBit f d].filter id).length =
          ([a,b,c,d].filter (charBit f)).length := by
        cases ha : charBit f a <;> cases hb : charBit f b <;>
        cases hc : charBit f c <;> cases hd : charBit f d <;> simp [ha,hb,hc,hd]
      rw [← same]
      exact signals (charBit f a) (charBit f b) (charBit f c) (charBit f d)
    have full_eq (f : F) : full f = (([a,b,c,d].filter (charBit f)).length == 4) := by
      simp only [full, w, word]
      cases ha : charBit f a <;> cases hb : charBit f b <;>
      cases hc : charBit f c <;> cases hd : charBit f d <;> simp [ha,hb,hc,hd,pack]
    have hhit := indicator_cap fs nd w (word_inj a b c d rk) hit
        (positive support (fs.any full)) (by
      intro f hf hh
      have mem : w f ∈ support := cover f hf
      have ok : fs.any full || w f != 15 := by
        by_cases h : w f = 15
        · have e : fs.any full = true := List.any_eq_true.mpr ⟨f,hf,by simp [full,h]⟩
          simp [e]
        · simp [h]
      exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp hh,
        Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr mem, ok⟩⟩)
    have hfull := indicator_cap fs nd w (word_inj a b c d rk) full
        (if fs.any full then [15] else []) (by
      intro f hf hh
      have e := List.any_eq_true.mpr ⟨f,hf,hh⟩
      simpa [e,full] using hh)
    simp only [units, sumList_add, ← full_eq]
    have last : sumList (fun f => b2n (full f)) fs ≤ b2n (fs.any full) := by
      cases hh : fs.any full
      · exact (show _ ≤ 0 from by simpa only [hh, Bool.false_eq_true, ↓reduceIte,
          List.length_nil] using hfull)
      · exact (show _ ≤ 1 from by simpa only [hh, ↓reduceIte, List.length_singleton] using hfull)
    exact Nat.add_le_add hhit last

/-- A common span of at most three generators bounds the number of branching
characters of a full-rank four-occurrence star. The second unit at degree four
is charged only when that selector belongs to the supplied character list. -/
theorem four_span (ts fs gs : List F) (four : ts.length = 4) (nd : fs.Nodup)
    (rk : ∀ f : F, 0<f.val → ts.any (charBit f)=true)
    (short : gs.length ≤ 3) (cover : fs ⊆ span gs) :
    sumList (fun f => (ts.filter (charBit f)).length - 2) fs ≤
      gs.length + b2n (fs.any (fun f => ((ts.filter (charBit f)).length == 4))) := by
  match ts with
  | [a,b,c,d] =>
    let w := word a b c d
    let full := fs.any (fun f => (([a,b,c,d].filter (charBit f)).length == 4))
    have localCover (f : F) (hf : f ∈ fs) : w f ∈ span (gs.map w) := by
      rw [← word_span]
      exact List.mem_map.mpr ⟨f, cover hf, rfl⟩
    have h := four_supported a b c d fs (span (gs.map w)) nd rk localCover
    have cap := positive_span (gs.map w) (by simpa) full
    rw [List.length_map] at cap
    exact Nat.le_trans h (Nat.add_le_add_right cap _)
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at four

private theorem four_absolute (ts fs : List F) (four : ts.length = 4) (nd : fs.Nodup)
    (rk : ∀ f : F, 0 < f.val → ts.any (charBit f) = true) :
    sumList (fun f => (ts.filter (charBit f)).length - 2) fs ≤ 6 := by
  match ts with
  | [a,b,c,d] =>
    let full := fs.any (fun f => (([a,b,c,d].filter (charBit f)).length == 4))
    have h := four_supported a b c d fs (finList 16) nd rk (fun f _ => mem_finList _)
    have cap : (positive (finList 16) full).length ≤ 5 := List.length_filter_le _ _
    have extra : b2n full ≤ 1 := by cases full <;> decide
    exact Nat.le_trans h (Nat.add_le_add cap extra)
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at four

/-- Branch capacity for a common span certificate. Rank-deficient stars and all
other degrees use the pointwise degree estimate. -/
def capacity (ts fs gs : List F) : Nat :=
  let ordinary := (ts.length - 2) * fs.length
  if ts.length = 4 ∧ 15 ≤ weight ts then
    min ordinary (min (fs.length + 1)
      (if gs.length ≤ 3 then
        gs.length + b2n (fs.any (fun f => ((ts.filter (charBit f)).length == 4)))
       else 6))
  else ordinary

theorem sum_le_capacity (ts fs gs : List F) (nd : fs.Nodup)
    (covered : fs ⊆ span gs) :
    sumList (fun f => (ts.filter (charBit f)).length - 2) fs ≤ capacity ts fs gs := by
  have ordinary := sumList_le (fun f => (ts.filter (charBit f)).length - 2)
    (fun _ => ts.length - 2) fs
    (fun f _ => Nat.sub_le_sub_right (List.length_filter_le (charBit f) ts) 2)
  rw [sumList_const] at ordinary
  unfold capacity
  split
  · rename_i full
    have rk := all_visible ts full.2
    apply Nat.le_min.mpr
    refine ⟨ordinary, Nat.le_min.mpr ⟨LocalBranch.four_sum ts fs full.1 nd rk, ?_⟩⟩
    split
    · exact four_span ts fs gs full.1 nd rk ‹gs.length ≤ 3› covered
    · exact four_absolute ts fs full.1 nd rk
  · exact ordinary

variable [DecidableEq LinVec]

/-- The selected raw degree counts the actual operand occurrences, including
parallel occurrences and both slots of a loop. -/
theorem physical_unique (ks : List LinVec) (rs : List Row) (k : LinVec) (hk : k ∈ ks)
    (four : (tags rs k).length = 4) (rk : 15 ≤ weight (tags rs k))
    (f g : F) (hf : selectedDegree ks f rs (index ks k hk) = 4)
    (hg : selectedDegree ks g rs (index ks k hk) = 4) : f = g := by
  rw [selected_star] at hf hg
  exact LocalBranch.unique_full _ (all_visible _ rk) f g
    (List.length_filter_eq_length_iff.mp (hf.trans four.symm))
    (List.length_filter_eq_length_iff.mp (hg.trans four.symm))

/-- Every summand refers to the same tagged product rows and the same near list. -/
theorem physical_vertex (ks : List LinVec) (rs : List Row) (k : LinVec) (hk : k ∈ ks)
    (gs : List F) :
    let fs := near (fun f => (active rs f ks).length)
    fs ⊆ span gs →
    sumList (fun f => selectedDegree ks f rs (index ks k hk) - 2) fs ≤
      capacity (tags rs k) fs gs := by
  simp only [selected_star]
  exact sum_le_capacity _ _ _ (List.filter_sublist.nodup (by decide))

/-- Sum the graph obstruction after capping each full-rank degree-four star by
the common span of the near characters. -/
theorem physical_failures (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f)) (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks)
    (gs : List F)
    (failed : (f : F) → List (Fin (active rs f ks).length))
    (ndf : ∀ f, (failed f).Nodup) (miss : ∀ f, ∀ i ∈ failed f, MissedLeaf (active rs f ks) f rs i) :
    let fs := near (fun f => (active rs f ks).length)
    fs ⊆ span gs →
    sumList (fun f => (failed f).length) fs ≤
      2 * fs.length + sumList (fun k => capacity (tags rs k) fs gs) ks := by
  let fs := near (fun f => (active rs f ks).length)
  let branch := fun f => sumList (fun k => ((tags rs k).filter (charBit f)).length - 2) ks
  dsimp only
  intro covered
  have counted := sumList_le (fun f => (failed f).length) (fun f => 2 + branch f) fs (by
    intro f hf
    have len : (active rs f ks).length = 33 := of_decide_eq_true (List.mem_filter.mp hf).2
    have pos : 0 < f.val := by
      by_cases z : f = 0
      · subst f
        have clear : active rs 0 ks = [] := by
          rw [active,active_filter ks _ nd]
          apply List.filter_eq_nil_iff.mpr
          intro k _
          have off : ∀ t : F, charBit 0 t = false := by decide
          simp [off]
        rw [clear] at len
        contradiction
      · exact Nat.pos_of_ne_zero (fun h => z (Fin.ext h))
    simpa only [branch, selected_total ks rs nd] using
      physical_budget _ len f pos rs (he f) (active_cover rs f ks cover) _ (ndf f) (miss f))
  rw [sumList_add, sumList_const] at counted
  change _ ≤ 2 * fs.length +
    sumList (fun f => sumList (fun k => ((tags rs k).filter (charBit f)).length - 2) ks) fs at counted
  rw [swap fs ks] at counted
  exact Nat.le_trans counted (Nat.add_le_add_left (sumList_le _ _ _ (fun k _ =>
    sum_le_capacity (tags rs k) fs gs (List.filter_sublist.nodup (by decide)) covered)) _)

/-- A single tagging of the exact physical multiplications supports the
near-span branch cap and the summed topology inequality. -/
theorem program_budget (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row, rs.map (fun r => (r.u,r.v)) =
      FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
    ∀ (ks : List LinVec), ks.Nodup → (∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks) →
      let fs := near (fun f => (active rs f ks).length)
      let gs := generators fs
      (∀ k (hk : k ∈ ks),
        sumList (fun f => selectedDegree ks f rs (index ks k hk) - 2) fs ≤
          capacity (tags rs k) fs gs) ∧
      ∀ (failed : (f : F) → List (Fin (active rs f ks).length)),
        (∀ f, (failed f).Nodup) → (∀ f, ∀ i ∈ failed f, MissedLeaf (active rs f ks) f rs i) →
        sumList (fun f => (failed f).length) fs ≤
          2 * fs.length + sumList (fun k => capacity (tags rs k) fs gs) ks := by
  obtain ⟨_,_,_,m,c,hr,hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hp,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p hr hc)
  refine ⟨rs,hp,fun ks nd cover => ?_⟩
  let fs := near (fun f => (active rs f ks).length)
  let gs := generators fs
  have covered : fs ⊆ span gs := generators_cover fs
  exact ⟨fun k hk => physical_vertex ks rs k hk gs covered,
    fun failed ndf miss => physical_failures ks rs nd he cover gs failed ndf miss covered⟩

end Matmul4x4.Proofs.NearSpanBranch
