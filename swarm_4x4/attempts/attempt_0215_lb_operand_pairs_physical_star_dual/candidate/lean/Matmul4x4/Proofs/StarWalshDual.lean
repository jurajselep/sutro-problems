import Matmul4x4.Proofs.WalshEndpointIdentity
import Matmul4x4.Proofs.PhysicalFrontierCuts
namespace Matmul4x4.Proofs.StarWalshDual
open Pigeonhole Algebra CharacterRows CharacterIntersection EndpointStarBudget GlobalEndpointBudget
open WalshEndpointIdentity TaggedAdjacency
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem perm_sum {V} {xs ys : List V} (p : xs.Perm ys) (g : V→Nat) :
    sumList g xs=sumList g ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem sum_map {V K} (xs : List V) (g : V→K) (w : K→Nat) :
    sumList (fun x => w (g x)) xs=sumList w (xs.map g) := by induction xs <;> simp [*]

private theorem toggle_sum (g : F) (a : F→Nat) :
    sumList (fun f => a (LocalBranch.plus g f)) (finList 16)=sumList a (finList 16) := by
  have p : ∀ g : F, ((finList 16).map (LocalBranch.plus g)).Perm (finList 16) := by decide
  rw [sum_map]; exact perm_sum (p g) a

private theorem plus_bit : ∀ g f t : F, charBit (LocalBranch.plus g f) t =
    bxor (charBit g t) (charBit f t) := by decide
private theorem eight : ∀ (t : F), 0<t.val →
  sumList (fun f => b2n (charBit f t)) (finList 16)=8 := by decide
private theorem std : ∀ (t : F), 0<t.val → 2*on t base=512 := by decide

/-- On a binary operand star the signed visibility sum across any character
hyperplane is nonnegative, even if tags repeat or fail to span a maximal subspace. -/
theorem star_dual (ts : List F) (t : F) (nz : 0<t.val) :
    weight ts+8*leaf t ts ≤ 2*on t (lit ts) := by
  by_cases single : ts=[t]
  · subst ts
    exact (by decide : ∀ t : F, 0<t.val → weight [t]+8*leaf t [t] ≤ 2*on t (lit [t])) t nz
  have off : leaf t ts = 0 := by simp [leaf,single,b2n]
  rw [off,Nat.mul_zero,Nat.add_zero]
  let a := lit ts
  let good := fun f : F => if charBit f t then a f else 0
  let bad := fun f : F => if charBit f t then 0 else a f
  have split : weight ts = sumList good (finList 16)+sumList bad (finList 16) := by
    rw [←sumList_add]
    apply sum_congr
    intro f _
    cases h : charBit f t <;> simp [good,bad,h,a,lit]
  change weight ts≤2*sumList good (finList 16)
  by_cases dark : ∃ g, charBit g t=true ∧ ts.any (charBit g)=false
  · obtain ⟨g,hg,zero⟩ := dark
    have tog (f : F) : bad (LocalBranch.plus g f)=good f := by
      have stable : ts.any (charBit (LocalBranch.plus g f))=ts.any (charBit f) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        constructor
        · rintro ⟨u,hu,yes⟩
          have zz : charBit g u=false := by
            cases h : charBit g u with
            | false => rfl
            | true => exact False.elim (by have yes : ts.any (charBit g)=true := List.any_eq_true.mpr ⟨u,hu,h⟩; rw [zero] at yes; contradiction)
          exact ⟨u,hu,by simpa only [plus_bit,zz,false_bxor] using yes⟩
        · rintro ⟨u,hu,yes⟩
          have zz : charBit g u=false := by
            cases h : charBit g u with
            | false => rfl
            | true => exact False.elim (by have yes : ts.any (charBit g)=true := List.any_eq_true.mpr ⟨u,hu,h⟩; rw [zero] at yes; contradiction)
          exact ⟨u,hu,by rw [plus_bit,zz,false_bxor,yes]⟩
      unfold bad good a lit
      rw [plus_bit,hg,stable]
      cases charBit f t <;> rfl
    have eq := toggle_sum g bad
    rw [show (fun f => bad (LocalBranch.plus g f))=good from funext tog] at eq
    omega
  · have allGood (f : F) : good f=b2n (charBit f t) := by
      cases h : charBit f t with
      | false => simp [good,h,b2n]
      | true =>
        have must : ts.any (charBit f)=true := by
          cases h' : ts.any (charBit f) with
          | true => rfl
          | false => exact False.elim (dark ⟨f,h,h'⟩)
        simp only [good,h,a,lit,must,ite_true]
    have count := (sum_congr (finList 16) good _ (fun f _ => allGood f)).trans (eight t nz)
    have cap := sumList_le (lit ts) (fun _ => 1) (finList 16) (fun f _ => by cases h : ts.any (charBit f) <;> simp [lit,h,b2n])
    change weight ts≤_ at cap
    simp only [sumList_const,Nat.one_mul,length_finList] at cap
    omega

variable [DecidableEq LinVec]
/-- Every extra unit of total visibility can improve the per-tag singleton allowance
by at most one eighth. No assumption on the degree distribution is needed. -/
theorem slots (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f,selected f rs=omegaMat4 (f16Mat f)) (cover : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (t : F) (nz : 0<t.val) :
    448+8*sumList (fun k => leaf t (tags rs k)) ks + 2*ContractedEndpointBudget.B rs ks +
      ContractedEndpointBudget.C rs ks ≤ 4*ks.length+8*rs.length := by
  let n := fun f => (active rs f ks).length
  let litAt := fun k => lit (tags rs k)
  let W := sumList n (finList 16)
  have each (f : F) : sumList (fun k => litAt k f) ks=n f := by
    rw [show n f=(ks.filter fun k => (tags rs k).any (charBit f)).length from by change (CharacterCount.activeKeys _ _ _ _).length=_; rw [active_filter ks _ nd]; rfl]
    exact count_indicator _ _
  have mass := incidence_total ks rs nd
  have less := sumList_le _ _ ks (fun k _ => star_dual (tags rs k) t nz)
  rw [sumList_add,sum_scale,sum_scale] at less
  have coord : sumList (fun k => on t (litAt k)) ks=on t n := by
    unfold on
    rw [swap]
    apply sum_congr
    intro f _
    cases h : charBit f t <;> simp [h,sumList_const,each]
  rw [← mass] at less
  change W+8*_≤2*sumList (fun k => on t (litAt k)) ks at less
  rw [coord] at less
  have floor (f : F) : base f≤n f := by
    by_cases z : f=0
    · simp [base,z]
    · obtain ⟨_,a,b⟩ := f16Mat_invertible f (Nat.pos_of_ne_zero (fun q => z (Fin.ext q)))
      rw [show base f=32 by simp [base,z]]
      apply invertible_mat4_imDim_32 a b
      intro i; rw [←he]; exact InverseLeaf.selected_iota _ _ _ (active_cover rs f ks cover) i
  let surplus := fun f => n f-base f
  have eq : n=fun f => base f+surplus f := funext fun f => by dsimp [surplus]; have := floor f; omega
  have wt : W=480+sumList surplus (finList 16) := by
    change sumList n _=_
    rw [eq,sumList_add]; rfl
  have ub : on t n ≤ on t base+sumList surplus (finList 16) := by
    change sumList (fun f => if charBit f t then n f else 0) _ ≤ _
    unfold on
    rw [eq,←sumList_add]
    apply sumList_le
    intro f _
    cases h : charBit f t <;> simp [h]
  have lin (d : Nat) : cap d+2*(d-2)+b2n (decide (4≤d))≤4+4*d := by
    match d with
    | 0 | 1 | 2 | 3 => decide
    | d+4 => simp [cap,b2n]; omega
  let deg := fun k => (tags rs k).length
  let br := fun k => deg k-2
  let freq := fun k => b2n (decide (4≤deg k))
  have total := sumList_le (fun k => weight (tags rs k)+2*br k+freq k) (fun k => 4+4*deg k) ks (by
    intro k _
    have w:=weight_le (tags rs k)
    have e:=lin (deg k)
    change weight (tags rs k)+2*(deg k-2)+b2n (decide (4≤deg k))≤_
    change weight (tags rs k)≤cap (deg k) at w
    omega)
  have B : sumList br ks=ContractedEndpointBudget.B rs ks := rfl
  have C : sumList freq ks=ContractedEndpointBudget.C rs ks := count_indicator ks _
  have D : sumList deg ks=2*rs.length := degree_total ks rs nd cover
  rw [sumList_add,sumList_add,sumList_add,←mass,sumList_const,sum_scale,sum_scale,D,B,C] at total
  change W+2*ContractedEndpointBudget.B rs ks + ContractedEndpointBudget.C rs ks ≤
    4*ks.length+4*(2*rs.length) at total
  have norm := std t nz
  omega
end Matmul4x4.Proofs.StarWalshDual
