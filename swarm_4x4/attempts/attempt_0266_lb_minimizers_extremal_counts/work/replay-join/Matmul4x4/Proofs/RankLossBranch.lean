import Matmul4x4.Proofs.PhysicalBranchTotals

namespace Matmul4x4.Proofs.RankLossBranch
open Matmul4x4.Spec Algebra CharacterRows CharacterIntersection Pigeonhole
open TaggedAdjacency EndpointStarBudget GlobalEndpointBudget PhysicalCharacterBudget

private theorem xor_table : (finList 16).all (fun a => (finList 16).all (fun b =>
    (finList 16).all (fun t =>
      decide (charBit (LocalBranch.plus a b) t = bxor (charBit a t) (charBit b t))))) = true := by
  set_option maxRecDepth 16384 in
  set_option maxHeartbeats 3000000 in decide

private theorem xor_bit (a b t : F) :
    charBit (LocalBranch.plus a b) t = bxor (charBit a t) (charBit b t) :=
  of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ xor_table a) b) t)

private theorem xor_inv : (finList 16).all (fun a => (finList 16).all (fun b =>
    decide (LocalBranch.plus a (LocalBranch.plus a b) = b))) = true := by decide

private theorem xor_cancel (a b c : F) (h : LocalBranch.plus a b = LocalBranch.plus a c) : b=c := by
  have inv (x : F) : LocalBranch.plus a (LocalBranch.plus a x) = x :=
    of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ xor_inv a) x)
  simpa only [inv] using congrArg (LocalBranch.plus a) h

private theorem map_nodup {A B : Type} (xs : List A) (g : A → B) (nd : xs.Nodup)
    (inj : ∀ a b, g a=g b → a=b) : (xs.map g).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact nd.imp (fun ne eq => ne (inj _ _ eq))

def pattern (ts : List F) (f : F) := ts.map (charBit f)

/-- Each nonempty selection-pattern fiber translates injectively into the
invisible characters, including character zero. -/
theorem fiber_add_weight (ts : List F) (fs : List F) (nd : fs.Nodup) (bits : List Bool) :
    (fs.filter (fun f => pattern ts f == bits)).length + weight ts ≤ 16 := by
  let xs := fs.filter (fun f => pattern ts f == bits)
  let dark := (finList 16).filter (fun f => !(ts.any (charBit f)))
  have part : 16 = weight ts + dark.length := by
    have p := filter_partition_length (fun f => ts.any (charBit f))
      (fun f => !(ts.any (charBit f))) (finList 16) (fun _ _ => rfl)
    rw [← count_indicator] at p
    simpa only [weight, dark, show (finList 16).length = 16 by decide] using p
  have sub : xs.length ≤ dark.length := by
    cases e : xs with
    | nil => simp
    | cons a as =>
      have aIn : a ∈ xs := by simp [e]
      have aBits := beq_iff_eq.mp (List.mem_filter.mp aIn).2
      have nx : xs.Nodup := List.filter_sublist.nodup nd
      let shifted := xs.map (LocalBranch.plus a)
      have shiftNodup : shifted.Nodup := map_nodup xs _ nx (xor_cancel a)
      have inside : shifted ⊆ dark := by
        intro f hf
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
        have bBits := beq_iff_eq.mp (List.mem_filter.mp hb).2
        have eq : pattern ts a = pattern ts b := aBits.trans bBits.symm
        change ts.map (charBit a) = ts.map (charBit b) at eq
        apply List.mem_filter.mpr
        refine ⟨mem_finList _,?_⟩
        rw [Bool.not_eq_true']
        apply List.any_eq_false.mpr
        intro t ht
        rw [xor_bit, List.map_inj_left.mp eq t ht]
        cases charBit b t <;> decide
      have h := shiftNodup.length_le_of_subset inside
      simpa only [shifted,List.length_map,e] using h
  change xs.length + weight ts ≤ 16
  omega

def degree (ts : List F) (f : F) := (ts.filter (charBit f)).length

private theorem pattern_length (ts : List F) (f : F) :
    (pattern ts f).length = ts.length := List.length_map _

private theorem degree_pattern (ts : List F) (f : F) :
    degree ts f = ((pattern ts f).filter id).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases h : charBit f t <;> simp [degree,pattern,h] at * <;> exact ih

private def words (n : Nat) : List (List Bool) :=
  match n with
  | 0 => [[]]
  | n+1 => ((words n).map (false :: ·)) ++ ((words n).map (true :: ·))

private theorem word_mem (bs : List Bool) : bs ∈ words bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [words,ih]

private theorem sum_scale {A : Type} (xs : List A) (g : A → Nat) (m : Nat) :
    sumList (fun x => g x*m) xs = sumList g xs*m := by
  induction xs <;> simp [Nat.add_mul, *]

/-- The sum of excess over all possible degree-four patterns is six.
Visibility loss bounds the multiplicity of each pattern independently. -/
theorem four_sum (ts fs : List F) (d4 : ts.length=4) (nd : fs.Nodup) :
    sumList (fun f => degree ts f-2) fs ≤
      min (2*fs.length) (min (fs.length+(16-weight ts)) (6*(16-weight ts))) := by
  let excess := fun bs : List Bool => (bs.filter id).length-2
  let m := 16-weight ts
  have mult (bs : List Bool) : (fs.filter (fun f => pattern ts f == bs)).length ≤ m := by
    have := fiber_add_weight ts fs nd bs
    omega
  have ordinary := sumList_le (fun f => degree ts f-2) (fun _ => 2) fs (by
    intro f _
    have := List.length_filter_le (charBit f) ts
    unfold degree
    omega)
  rw [sumList_const] at ordinary
  have four := sumList_le (fun f => degree ts f-2)
    (fun f => 1+b2n (pattern ts f == [true,true,true,true])) fs (by
    intro f _
    have len := (pattern_length ts f).trans d4
    have bound := List.length_filter_le id (pattern ts f)
    rw [degree_pattern]
    by_cases full : ((pattern ts f).filter id).length = 4
    · have all := List.length_filter_eq_length_iff.mp (full.trans len.symm)
      have eq : pattern ts f = [true,true,true,true] := by
        have check : (words 4).all (fun bs =>
            decide ((∀ b ∈ bs, id b = true) → bs = [true,true,true,true])) = true := by decide
        apply of_decide_eq_true (List.all_eq_true.mp check _ _) all
        simpa only [pattern_length,d4] using word_mem (pattern ts f)
      simp [eq,b2n]
    · have q : ((pattern ts f).filter id).length-2 ≤ 1 := by omega
      exact Nat.le_trans q (Nat.le_add_right _ _))
  simp only [sumList_add,sumList_const,Nat.one_mul,count_indicator] at four
  have tally : sumList (fun f => degree ts f-2) fs ≤
      sumList (fun bs => excess bs * (fs.filter (fun f => pattern ts f == bs)).length) (words 4) := by
    have h := sumList_le (fun f => degree ts f-2)
      (fun f => sumList (fun bs => excess bs*b2n (pattern ts f == bs)) (words 4)) fs (by
      intro f _
      have mem : pattern ts f ∈ words 4 := by
        simpa only [pattern_length,d4] using word_mem (pattern ts f)
      have hit : ∀ (xs : List (List Bool)), pattern ts f ∈ xs →
          excess (pattern ts f) ≤ sumList (fun bs => excess bs*b2n (pattern ts f == bs)) xs := by
        intro xs h
        induction xs with
        | nil => simp at h
        | cons b rest ih =>
          rcases List.mem_cons.mp h with he|hm
          · subst b; simp [b2n]
          · exact Nat.le_trans (ih hm) (Nat.le_add_left _ _)
      rw [degree_pattern]
      exact hit _ mem)
    rw [swap fs (words 4)] at h
    have factor (bs : List Bool) :
        sumList (fun f => excess bs * b2n (pattern ts f == bs)) fs =
        excess bs * (fs.filter (fun f => pattern ts f == bs)).length := by
      rw [← count_indicator, Nat.mul_comm (excess bs), ← sum_scale]
      simp only [Nat.mul_comm]
    simpa only [factor] using h
  have total := sumList_le _ (fun bs => excess bs*m) (words 4)
    (fun bs _ => Nat.mul_le_mul_left _ (mult bs))
  rw [sum_scale, show sumList excess (words 4) = 6 by decide] at total
  exact Nat.le_min.mpr ⟨ordinary, Nat.le_min.mpr
    ⟨Nat.le_trans four (Nat.add_le_add_left (mult _) _), Nat.le_trans tally total⟩⟩

/-- The saturated degree-four case gives the sharp numerical bound. -/
theorem saturated_four (ts fs : List F) (d4 : ts.length=4) (nd : fs.Nodup)
    (full : weight ts=15) :
    sumList (fun f => degree ts f-2) fs ≤ min (2*fs.length) (min (fs.length+1) 6) := by
  simpa [full] using four_sum ts fs d4 nd

def capacity (ts : List F) (u : Nat) :=
  if ts.length=4 then min (2*u) (min (u+(16-weight ts)) (6*(16-weight ts)))
  else (ts.length-2)*u

variable [DecidableEq LinVec]

/-- A four-occurrence vertex in the actual tagged operand list satisfies the
rank-loss bound across precisely the 33-active characters. -/
theorem physical_vertex (ks : List LinVec) (rs : List Row) (k : LinVec) (hk : k ∈ ks)
    (four : (tags rs k).length=4) :
    let u := near (fun f => (active rs f ks).length)
    sumList (fun f => selectedDegree ks f rs (index ks k hk)-2) u ≤
      capacity (tags rs k) u.length := by
  simp only [selected_star,capacity,four]
  exact four_sum _ _ four (List.filter_sublist.nodup (by decide))

/-- Zero-tag leaves and degree-four rank losses share the incidence slack. -/
def chargedLoss (ts : List F) : Nat :=
  if ts.length=4 then 15-weight ts else if ts=[0] then 8 else 0

/-- Charge losses on the same physical cover as the near and major characters. -/
theorem physical_slack (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f)) (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks) :
    let n := fun f => (active rs f ks).length
    let loss := fun k => chargedLoss (tags rs k)
    480 + 2*(major n).length + (near n).length + sumList loss ks ≤
      sumList (fun k => cap (tags rs k).length) ks := by
  let n := fun f => (active rs f ks).length
  let loss := fun k => chargedLoss (tags rs k)
  have full (f : F) (hf : 0<f.val) : 32 ≤ n f := by
    obtain ⟨_,hab,hba⟩ := f16Mat_invertible f hf
    apply invertible_mat4_imDim_32 hab hba
    intro i
    rw [← he]
    exact InverseLeaf.selected_iota _ _ _ (active_cover rs f ks cover) i
  have demand := active_floor n full
  change _ ≤ sumList n (finList 16) at demand
  rw [incidence_total ks rs nd] at demand
  have supply := sumList_le (fun k => weight (tags rs k) + loss k)
    (fun k => cap (tags rs k).length) ks (by
      intro k _
      have bound := weight_le (tags rs k)
      by_cases d4 : (tags rs k).length=4
      · have w : weight (tags rs k) ≤ 15 := by simpa only [d4,cap] using bound
        simp only [loss,chargedLoss,d4,ite_eq_left,cap]
        omega
      · by_cases zero : tags rs k=[0]
        · simp only [loss,zero]
          decide
        · simpa [loss,chargedLoss,d4,zero] using bound)
  rw [sumList_add] at supply
  exact Nat.le_trans (Nat.add_le_add_right demand _) supply

/-- Sum the size-33 topology obstruction using the loss-sensitive local caps. -/
theorem physical_failures (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f)) (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (failed : (f : F) → List (Fin (active rs f ks).length))
    (ndf : ∀ f, (failed f).Nodup) (miss : ∀ f, ∀ i∈failed f, MissedLeaf (active rs f ks) f rs i) :
    let u := near (fun f => (active rs f ks).length)
    sumList (fun f => (failed f).length) u ≤
      2*u.length + sumList (fun k => capacity (tags rs k) u.length) ks := by
  let u := near (fun f => (active rs f ks).length)
  let branch := fun f => sumList (fun k => degree (tags rs k) f-2) ks
  have counted := sumList_le (fun f => (failed f).length) (fun f => 2+branch f) u (by
    intro f hf
    have len : (active rs f ks).length=33 := of_decide_eq_true (List.mem_filter.mp hf).2
    have pos : 0<f.val := by
      by_cases z : f=0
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
    simpa only [branch,degree,selected_total ks rs nd] using
      physical_budget _ len f pos rs (he f) (active_cover rs f ks cover) _ (ndf f) (miss f))
  rw [sumList_add,sumList_const] at counted
  change _ ≤ 2*u.length + sumList (fun f => sumList (fun k => degree (tags rs k) f-2) ks) u at counted
  rw [swap u ks] at counted
  refine Nat.le_trans counted (Nat.add_le_add_left (sumList_le _ _ _ ?_) _)
  intro k _
  unfold capacity
  split
  · rename_i d4
    exact four_sum _ _ d4 (List.filter_sublist.nodup (by decide))
  · have bound := sumList_le (fun f => degree (tags rs k) f-2) (fun _ => (tags rs k).length-2) u
      (fun f _ => Nat.sub_le_sub_right (List.length_filter_le (charBit f) _) 2)
    simpa only [sumList_const] using bound

/-- The program's exact products admit one shared tagging to which both the
loss budget and the failed-leaf bound apply. -/
theorem program_budget (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row, rs.map (fun r => (r.u,r.v)) =
      FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
    ∀ (ks : List LinVec), ks.Nodup → (∀ r∈rs,r.u∈ks ∧ r.v∈ks) →
      let n := fun f => (active rs f ks).length
      let u := near n
      let loss := fun k => chargedLoss (tags rs k)
      480 + 2*(major n).length + u.length + sumList loss ks ≤
        sumList (fun k => cap (tags rs k).length) ks ∧
      ∀ (failed : (f : F) → List (Fin (active rs f ks).length)),
        (∀ f, (failed f).Nodup) → (∀ f, ∀ i∈failed f, MissedLeaf (active rs f ks) f rs i) →
        sumList (fun f => (failed f).length) u ≤
          2*u.length + sumList (fun k => capacity (tags rs k) u.length) ks := by
  obtain ⟨_,_,_,m,c,hr,hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hp,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p hr hc)
  exact ⟨rs,hp,fun ks nd cover =>
    ⟨physical_slack ks rs nd he cover,physical_failures ks rs nd he cover⟩⟩

end Matmul4x4.Proofs.RankLossBranch
