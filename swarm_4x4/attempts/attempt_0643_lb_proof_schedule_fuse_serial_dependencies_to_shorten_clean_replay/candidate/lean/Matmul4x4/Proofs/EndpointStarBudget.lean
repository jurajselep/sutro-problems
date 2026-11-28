import Matmul4x4.Proofs.CharacterRows

section
namespace Matmul4x4.Proofs.LocalBranch
open Pigeonhole CharacterRows

abbrev F := Fin 16
def plus (a b : F) : F := ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by decide)⟩

private theorem table : (finList 16).all (fun a => (finList 16).all (fun b =>
    decide ((plus a b).val = 0 ↔ a=b) && (finList 16).all (fun t =>
    decide (charBit (plus a b) t = bxor (charBit a t) (charBit b t)))))=true := by
  set_option maxRecDepth 16384 in
  set_option maxHeartbeats 3000000 in decide

/-- A full-rank local tag list admits at most one character selecting every tag. -/
theorem unique_full (tags : List F) (rank : ∀ f : F, 0<f.val → tags.any (charBit f)=true)
    (a b : F) (ha : ∀ t∈tags, charBit a t=true) (hb : ∀ t∈tags, charBit b t=true) : a=b := by
  have test := forall_fin_of_all _ (forall_fin_of_all _ table a) b
  simp only [Bool.and_eq_true_iff] at test
  apply Classical.byContradiction
  intro ne
  have nz : 0<(plus a b).val := by
    have nq : (plus a b).val≠0 := fun h => ne ((of_decide_eq_true test.1).mp h)
    omega
  obtain ⟨t,ht,selected⟩ := List.any_eq_true.mp (rank _ nz)
  have same := of_decide_eq_true (forall_fin_of_all _ test.2 t)
  rw [ha t ht,hb t ht] at same
  rw [same] at selected
  contradiction

private theorem singleton_sum (a : F) (xs : List F) (nd : xs.Nodup) :
    sumList (fun f => if f=a then 1 else 0) xs ≤ 1 := by
  induction xs with
  | nil => simp [sumList]
  | cons f xs ih =>
    rw [sumList_cons]
    by_cases eq : f=a
    · subst f
      have hz := sumList_le (fun f : F => if f=a then 1 else 0) (fun _=>0) xs (by
        intro f hf
        have ne : f≠a := fun h => (List.nodup_cons.mp nd).1 (h ▸ hf)
        simp [ne])
      simp only [sumList_const,Nat.zero_mul] at hz
      simp only [ite_true]; omega
    · simp [eq,ih (List.nodup_cons.mp nd).2]

/-- For U distinct near characters, the local branch excess of four fully
independent incident tags is at most U+1. -/
theorem four_sum (tags near : List F) (four : tags.length=4) (nd : near.Nodup)
    (rank : ∀ f : F, 0<f.val → tags.any (charBit f)=true) :
    sumList (fun f => (tags.filter (charBit f)).length - 2) near ≤ near.length+1 := by
  let degree := fun f => (tags.filter (charBit f)).length
  have cap (f : F) : degree f ≤ 4 := by simpa [degree,four] using List.length_filter_le (charBit f) tags
  by_cases ex : ∃ a, degree a=4
  · obtain ⟨a,ha⟩ := ex
    have all_a := List.length_filter_eq_length_iff.mp (ha.trans four.symm)
    have bound := sumList_le (fun f => degree f - 2) (fun f => 1 + if f=a then 1 else 0) near (by
      intro f _
      by_cases e : f=a
      · subst f; simp [ha]
      · have lt : degree f ≠ 4 := fun h => e (unique_full tags rank _ _
            (List.length_filter_eq_length_iff.mp (h.trans four.symm)) all_a)
        have hc := cap f
        simp only [ite_eq_right e]; omega)
    rw [sumList_add,sumList_const,Nat.one_mul] at bound
    exact Nat.le_trans bound (Nat.add_le_add_left (singleton_sum a near nd) _)
  · have h := sumList_le (fun f => degree f - 2) (fun _=>1) near (by
      intro f _
      have ne : degree f ≠ 4 := fun h => ex ⟨f,h⟩
      have hc := cap f
      omega)
    rw [sumList_const,Nat.one_mul] at h
    exact Nat.le_trans h (by omega)

end Matmul4x4.Proofs.LocalBranch
end

section
namespace Matmul4x4.Proofs.EndpointStarBudget
open Pigeonhole CharacterRows
abbrev F := Fin 16

def cap : Nat → Nat
  | 0 => 0 | 1 => 8 | 2 => 12 | 3 => 14 | _+4 => 15

def weight (ts : List F) := sumList (fun f => b2n (ts.any (charBit f))) (finList 16)

private theorem single : (finList 16).all (fun a => decide (weight [a] ≤ 8)) = true := by decide
private theorem double : (finList 16).all (fun a => (finList 16).all (fun b =>
    decide (weight [a,b] ≤ 12))) = true := by decide
private theorem triple : (finList 16).all (fun a => (finList 16).all (fun b =>
    (finList 16).all (fun c => decide (weight [a,b,c] ≤ 14)))) = true := by
  set_option maxRecDepth 16384 in
  set_option maxHeartbeats 4000000 in decide

private theorem bit_zero (t : F) : charBit 0 t=false := of_decide_eq_true
  (forall_fin_of_all (fun a => decide (charBit 0 a=false)) (by decide) t)

private def nz (f : F) := if f=0 then 0 else 1

private theorem visibility_le (ts : List F) (f : F) : b2n (ts.any (charBit f)) ≤ nz f := by
  by_cases h : f=0
  · subst f
    have hz : ts.any (charBit 0) = false := List.any_eq_false.mpr (fun t _ => by simp [bit_zero])
    simp [nz,b2n,hz]
  · simp [nz,h,b2n]; split <;> decide

theorem weight_le (ts : List F) : weight ts ≤ cap ts.length := by
  rcases ts with _|⟨a,ts⟩
  · simp [weight,cap,b2n,sumList_const]
  rcases ts with _|⟨b,ts⟩
  · exact of_decide_eq_true (forall_fin_of_all _ single a)
  rcases ts with _|⟨c,ts⟩
  · exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ double a) b)
  rcases ts with _|⟨d,ts⟩
  · exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _
      (forall_fin_of_all _ triple a) b) c)
  exact Nat.le_trans (sumList_le _ _ _ (fun f _ => visibility_le (a::b::c::d::ts) f))
    (show sumList nz (finList 16) ≤ 15 by decide)

theorem point_eq {V : Type} (xs : List V) (p q : V → Nat)
    (hle : ∀ x∈xs, p x ≤ q x) (hs : sumList q xs ≤ sumList p xs) :
    ∀ x∈xs, p x=q x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hle a (.head _)
    have ht (x) (hx : x ∈ xs) := hle x (.tail _ hx)
    have hn := sumList_le _ _ xs ht
    simp only [sumList_cons] at hs
    intro x hx
    rcases List.mem_cons.mp hx with e|h
    · subst x; omega
    · exact ih ht (by omega) _ h

theorem all_visible (ts : List F) (h : 15 ≤ weight ts) (f : F) (hf : 0<f.val) :
    ts.any (charBit f)=true := by
  have en : sumList nz (finList 16)=15 := by decide
  have q := point_eq (finList 16) (fun f => b2n (ts.any (charBit f))) nz (fun t _ => visibility_le ts t)
    (by rw [en]; exact h) f (mem_finList _)
  have ne : f ≠ 0 := fun he => Nat.lt_irrefl 0 (by simpa only [he, Fin.val_zero] using hf)
  cases ht : ts.any (charBit f)
  · simp [nz,b2n,ne,ht] at q
  · rfl

theorem swap {V K : Type} (xs : List V) (ys : List K) (w : V → K → Nat) :
    sumList (fun x => sumList (w x) ys) xs = sumList (fun y => sumList (fun x => w x y) xs) ys := by
  induction xs with
  | nil => simp [sumList_const]
  | cons x xs ih => simp only [sumList_cons,sumList_add,ih]

/-- The maximum contribution of one physical endpoint to the U near characters. -/
def branchCap (tight : Bool) (u d : Nat) :=
  if tight && d==4 then min ((d-2)*u) (u+1) else (d-2)*u

theorem branches {V : Type} (ks : List V) (tags : V → List F) (near : List F)
    (nd : near.Nodup) (tight : Bool)
    (h : tight=true → sumList (fun k => cap (tags k).length) ks ≤ sumList (fun k => weight (tags k)) ks) :
    sumList (fun f => sumList (fun k => ((tags k).filter (charBit f)).length-2) ks) near ≤
      sumList (fun k => branchCap tight near.length (tags k).length) ks := by
  rw [swap near ks]
  apply sumList_le
  intro k hk
  have ordinary := sumList_le (fun f => ((tags k).filter (charBit f)).length-2)
    (fun _ => (tags k).length-2) near (fun f _ => Nat.sub_le_sub_right (List.length_filter_le _ _) 2)
  rw [sumList_const] at ordinary
  unfold branchCap
  split
  · rename_i branch
    obtain ⟨ht,hd⟩ := Bool.and_eq_true_iff.mp branch
    have d4 : (tags k).length = 4 := beq_iff_eq.mp hd
    have atcap := point_eq ks _ _ (fun x _ => weight_le (tags x)) (h ht) k hk
    have rk := all_visible (tags k) (by rw [atcap,d4]; decide)
    exact Nat.le_min.mpr ⟨ordinary,LocalBranch.four_sum _ _ d4 nd rk⟩
  · exact ordinary

end Matmul4x4.Proofs.EndpointStarBudget
end
