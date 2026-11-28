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


private theorem sum_perm {A : Type} (g : A → Nat) {xs ys : List A} (h : xs.Perm ys) :
    sumList g xs = sumList g ys := by
  induction h <;> simp [sumList, *, Nat.add_left_comm]

private theorem sum_map {A B : Type} (xs : List A) (g : A → B) (w : B → Nat) :
    sumList w (xs.map g) = sumList (fun x => w (g x)) xs := by
  induction xs <;> simp [sumList, *]

private def busy : List (List Bool) :=
  (words 4).filter (fun bs => decide (3 ≤ (bs.filter id).length))

private def excess (bs : List Bool) := (bs.filter id).length - 2

private theorem busy_length : busy.length = 5 := by decide
private theorem busy_sum : sumList excess busy = 6 := by decide
private theorem busy_nodup : busy.Nodup := by decide

private theorem busy_even (i : Fin 4) :
    sumList (fun bs => b2n ((bs[i.val]?).getD false)) busy % 2 = 0 :=
  of_decide_eq_true (forall_fin_of_all (fun j => decide
    (sumList (fun bs => b2n ((bs[j.val]?).getD false)) busy % 2 = 0)) (by decide) i)

private theorem pattern_inj (ts : List F) (full : weight ts = 15)
    (a b : F) (eq : pattern ts a = pattern ts b) : a = b := by
  apply Classical.byContradiction
  intro ne
  have h := fiber_add_weight ts [a,b] (by simp [ne]) (pattern ts a)
  simp [eq,full] at h

/-- Six characters with even incidence on every tag miss at least one of the
five positive branch patterns of a fully visible four-occurrence star. -/
theorem parity_four_sum (ts fs : List F) (d4 : ts.length=4) (nd : fs.Nodup)
    (full : weight ts=15) (six : fs.length=6) (nz : ∀ f∈fs, 0<f.val)
    (even : ∀ t : F, sumList (fun f => b2n (charBit f t)) fs % 2=0) :
    sumList (fun f => degree ts f-2) fs ≤ 5 := by
  let ps := fs.map (pattern ts)
  have pn : ps.Nodup := map_nodup fs _ nd (pattern_inj ts full)
  have plen : ps.length=6 := by simp [ps,six]
  have word (bs) (hb : bs∈ps) : bs∈words 4 := by
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hb
    simpa only [pattern_length,d4] using word_mem (pattern ts f)
  have nozero : [false,false,false,false] ∉ ps := by
    intro h
    obtain ⟨f,hf,e⟩ := List.mem_map.mp h
    obtain ⟨t,ht,hb⟩ := List.any_eq_true.mp
      (all_visible ts (Nat.le_of_eq full.symm) f (nz f hf))
    have hm := List.mem_map.mpr ⟨t,ht,hb⟩
    change true ∈ pattern ts f at hm
    simp [e] at hm
  have pe (i : Fin 4) : sumList (fun bs => b2n ((bs[i.val]?).getD false)) ps % 2=0 := by
    rw [sum_map]
    have iv : i.val<ts.length := d4.symm ▸ i.isLt
    simpa [pattern,List.getElem?_eq_getElem iv] using even ts[i.val]
  let positive := fun bs : List Bool => decide (3 ≤ (bs.filter id).length)
  have contained : ps.filter positive ⊆ busy := by
    intro bs hb
    obtain ⟨hin,hp⟩ := List.mem_filter.mp hb
    exact List.mem_filter.mpr ⟨word bs hin,hp⟩
  by_cases all : busy ⊆ ps
  · have hp : (ps.filter positive).Perm busy :=
      (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup pn) busy_nodup).mpr (fun bs =>
        ⟨fun h => contained h,fun h => List.mem_filter.mpr ⟨all h,(List.mem_filter.mp h).2⟩⟩)
    have split := List.filter_append_perm positive ps
    have perm := ((hp.append_right (ps.filter fun x => !positive x)).symm.trans split)
    have length := perm.length_eq
    simp only [List.length_append,busy_length,plen] at length
    obtain ⟨bs,hbs⟩ := List.length_eq_one_iff.mp (show (ps.filter fun x => !positive x).length=1 by omega)
    rw [hbs] at perm
    have mem : bs∈ps := perm.mem_iff.mp (by simp)
    have z (i : Fin 4) : (bs[i.val]?).getD false = false := by
      have eq := sum_perm (fun v : List Bool => b2n ((v[i.val]?).getD false)) perm
      rw [sumList_append,sumList_cons,sumList_nil,Nat.add_zero] at eq
      have a := pe i
      have b := busy_even i
      cases hb : (bs[i.val]?).getD false
      · rfl
      · have one : b2n ((bs[i.val]?).getD false) = 1 := by rw [hb]; rfl
        rw [one] at eq
        omega
    have table : (words 4).all (fun v =>
        decide ((∀ i : Fin 4, (v[i.val]?).getD false=false) → v=[false,false,false,false]))=true := by decide
    have e := of_decide_eq_true (List.all_eq_true.mp table bs (word bs mem)) z
    exact False.elim (nozero (e ▸ mem))
  · obtain ⟨bs,hb,hm⟩ : ∃ bs∈busy, bs∉ps := by
      apply Classical.byContradiction
      intro no
      apply all
      intro x hx
      exact Classical.byContradiction (fun hn => no ⟨x,hx,hn⟩)
    let taken := busy.filter (fun x => decide (x∈ps))
    have perm : (ps.filter positive).Perm taken :=
      (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup pn)
        (List.filter_sublist.nodup busy_nodup)).mpr (fun x => by
          constructor
          · intro h
            exact List.mem_filter.mpr ⟨contained h,decide_eq_true ((List.mem_filter.mp h).1)⟩
          · intro h
            obtain ⟨hh,hin⟩ := List.mem_filter.mp h
            exact List.mem_filter.mpr ⟨of_decide_eq_true hin,(List.mem_filter.mp hh).2⟩)
    have partition := filter_partition_sumList excess (fun x => decide (x∈ps))
      (fun x => !decide (x∈ps)) busy (by simp)
    have epos : 1 ≤ excess bs := by
      have h := of_decide_eq_true (List.mem_filter.mp hb).2
      unfold excess
      omega
    have lower : 1 ≤ sumList excess (busy.filter fun x => !decide (x∈ps)) := by
      have hin : bs ∈ busy.filter (fun x => !decide (x∈ps)) := by simp [hb,hm]
      have ge : excess bs ≤ sumList excess (busy.filter fun x => !decide (x∈ps)) := by
        generalize busy.filter (fun x => !decide (x∈ps)) = xs at hin ⊢
        clear partition
        induction xs with
        | nil => simp at hin
        | cons x xs ih =>
          rcases List.mem_cons.mp hin with rfl|hh
          · simp
          · exact Nat.le_trans (ih hh) (Nat.le_add_left _ _)
      exact Nat.le_trans epos ge
    have off : sumList excess (ps.filter fun x => !positive x)=0 := by
      apply Nat.le_zero.mp
      have bound := sumList_le excess (fun _ => 0) (ps.filter fun x => !positive x) (by
        intro x hx
        have no : ¬3≤(x.filter id).length := by
          have hh : (!positive x)=true := (List.mem_filter.mp hx).2
          simpa [positive] using hh
        unfold excess
        omega)
      simpa only [sumList_const,Nat.zero_mul] using bound
    have eq := filter_partition_sumList excess positive (fun x => !positive x) ps (by simp)
    rw [off,Nat.add_zero,sum_perm excess perm] at eq
    rw [busy_sum] at partition
    have total : sumList (fun f => degree ts f-2) fs = sumList excess ps := by
      simp only [ps,sum_map,degree_pattern,excess]
    rw [total,eq]
    change 6 = sumList excess taken + _ at partition
    omega

end Matmul4x4.Proofs.RankLossBranch
