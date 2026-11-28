import Matmul4x4.Proofs.GlobalEndpointBudget

namespace Matmul4x4.Proofs.WalshEndpointIdentity
open Pigeonhole Algebra CharacterRows EndpointStarBudget GlobalEndpointBudget TaggedAdjacency

/-- The positive half of the unnormalized Walsh transform. The signed coefficient
with the negative-on-visible convention is total minus twice this number. -/
def on (t : F) (p : F → Nat) := sumList (fun f => if charBit f t then p f else 0) (finList 16)
def lit (ts : List F) (f : F) := b2n (ts.any (charBit f))
def leaf (t : F) (ts : List F) := b2n (ts==[t])
def joint (t : F) : List F → Nat
  | [a,b] => b2n (t==a || t==b || t==LocalBranch.plus a b)
  | _ => 0
def quad (ts : List F) := b2n (ts.length==4)

private theorem one : ∀ (a t : F), 0<t.val → weight [a]=8 →
    2*on t (lit [a]) = 8 + 8*leaf t [a] := by decide
private theorem two : ∀ (a b t : F), 0<t.val → weight [a,b]=12 →
    2*on t (lit [a,b]) = 12 + 4*joint t [a,b] := by
  set_option maxRecDepth 16384 in
  set_option maxHeartbeats 4000000 in decide

def base (f : F) := if f=0 then 0 else 32
private theorem base_on : ∀ (t : F), 0<t.val → on t base=256 := by decide
private theorem base_sum : sumList base (finList 16)=480 := by decide
private theorem one_on : ∀ (t : F), 0<t.val →
    on t (fun f => if f=0 then 0 else 1)=8 := by decide

theorem local_identity (ts : List F) (shape : ts.length≤2 ∨ ts.length=4)
    (sat : weight ts=cap ts.length) (t : F) (nz : 0<t.val) :
    2*on t (lit ts)=weight ts+8*leaf t ts+4*joint t ts+quad ts := by
  rcases shape with small | four
  · rcases ts with _|⟨a,ts⟩
    · simp [lit,on,weight,leaf,joint,quad,b2n,sumList_const]
    rcases ts with _|⟨b,ts⟩
    · have h := one a t nz sat
      simpa [sat,cap,quad,joint,b2n] using h
    rcases ts with _|⟨c,ts⟩
    · have h := two a b t nz sat
      simpa [sat,cap,quad,leaf,b2n] using h
    · simp at small
  · have hw : weight ts=15 := sat.trans (by rw [four]; rfl)
    have point (f : F) : lit ts f=(if f=0 then 0 else 1) := by
      by_cases z : f=0
      · subst f
        have off : ∀ u : F, charBit 0 u=false := by decide
        simp [lit,b2n,off]
      · have pos := Nat.pos_of_ne_zero (fun h => z (Fin.ext h))
        simp [lit,b2n,z,all_visible ts (Nat.le_of_eq hw.symm) f pos]
    have eq := funext point
    have nl : ts≠[t] := fun h => by simp [h] at four
    have nj : joint t ts=0 := by
      rcases ts with _|⟨a,ts⟩ <;> try rfl
      rcases ts with _|⟨b,ts⟩ <;> try rfl
      rcases ts with _|⟨c,ts⟩
      · simp at four
      · rfl
    rw [eq,one_on t nz,hw,nj]
    simp [leaf,quad,b2n,four,nl]

theorem sum_scale {V : Type} (ks : List V) (k : Nat) (p : V → Nat) :
    sumList (fun x => k*p x) ks = k*sumList p ks := by
  induction ks <;> simp [sumList,Nat.mul_add, *]

theorem sum_congr {V : Type} (ks : List V) (a b : V → Nat) (hp : ∀ k∈ks, a k=b k) :
    sumList a ks=sumList b ks := Nat.le_antisymm (sumList_le _ _ _ (fun k hk => Nat.le_of_eq (hp k hk)))
      (sumList_le _ _ _ (fun k hk => Nat.le_of_eq (hp k hk).symm))

private theorem on_sum {V : Type} (ks : List V) (p : V → F → Nat) (t : F) :
    on t (fun f => sumList (fun k => p k f) ks)=sumList (fun k => on t (p k)) ks := by
  unfold on
  rw [swap ks (finList 16)]
  apply sum_congr
  intro f _
  cases charBit f t <;> simp [sumList_const]

private theorem on_add (t : F) (p q : F → Nat) :
    on t (fun f => p f+q f) = on t p+on t q := by
  unfold on
  rw [←sumList_add]
  apply sum_congr
  intro f _
  cases charBit f t <;> simp

private theorem on_scale (t : F) (n : Nat) (p : F → Nat) :
    on t (fun f => n*p f)=n*on t p := by
  unfold on
  rw [←sum_scale]
  apply sum_congr
  intro f _
  cases charBit f t <;> simp

/-- Counts are unnormalized. The surplus contributes its signed Walsh coefficient;
it may encode size 33 or sizes above 34. The equality requires no rank assumptions. -/
theorem identity {V : Type} (ks : List V) (tags : V → List F) (high : F → Bool) (surplus : F → Nat)
    (shape : ∀ k∈ks, (tags k).length≤2 ∨ (tags k).length=4)
    (saturated : ∀ k∈ks, weight (tags k)=cap (tags k).length)
    (activity : ∀ f, sumList (fun k => lit (tags k) f) ks = base f+2*b2n (high f)+surplus f)
    (t : F) (nz : 0<t.val) :
    8*sumList (fun k => leaf t (tags k)) ks + 4*sumList (fun k => joint t (tags k)) ks +
      sumList (fun k => quad (tags k)) ks + 2*sumList (fun f => b2n (high f)) (finList 16) +
      sumList surplus (finList 16) = 32+4*on t (fun f => b2n (high f))+2*on t surplus := by
  have h := sum_congr ks _ _ (fun k hk => local_identity (tags k) (shape k hk) (saturated k hk) t nz)
  simp only [sum_scale,sumList_add] at h
  have W := swap ks (finList 16) (fun k f => lit (tags k) f)
  change sumList (fun k => weight (tags k)) ks = _ at W
  simp only [activity,sumList_add,sum_scale,base_sum] at W
  have P := on_sum ks (fun k f => lit (tags k) f) t
  simp only [activity,on_add,on_scale,base_on t nz] at P
  rw [W,←P] at h
  let H := sumList (fun f => b2n (high f)) (finList 16)
  let J := sumList (fun k => joint t (tags k)) ks
  let L := sumList (fun k => leaf t (tags k)) ks
  let Q := sumList (fun k => quad (tags k)) ks
  let seen := on t (fun f => b2n (high f))
  let tail := sumList surplus (finList 16)
  change 2*((256+2*seen)+on t surplus) = (((480+2*H+tail)+8*L)+4*J)+Q at h
  change 8*L+4*J+Q+2*H+tail=32+4*seen+2*on t surplus
  omega

variable [DecidableEq LinVec]

/-- Direct physical form for the same active endpoint enumeration as attempt 170. -/
theorem physical (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (high : F → Bool) (surplus : F → Nat)
    (shape : ∀ k∈ks, (tags rs k).length≤2 ∨ (tags rs k).length=4)
    (sat : ∀ k∈ks, weight (tags rs k)=cap (tags rs k).length)
    (hs : ∀ f, (active rs f ks).length = (if f=0 then 0 else 32)+2*b2n (high f)+surplus f)
    (t : F) (nz : 0<t.val) :
    8*sumList (fun k => leaf t (tags rs k)) ks + 4*sumList (fun k => joint t (tags rs k)) ks +
      sumList (fun k => quad (tags rs k)) ks + 2*sumList (fun f => b2n (high f)) (finList 16) +
      sumList surplus (finList 16) = 32+4*on t (fun f => b2n (high f))+2*on t surplus := by
  apply identity ks (tags rs) high surplus shape sat _ t nz
  intro f
  have act := hs f
  rw [active,active_filter ks _ nd,←count_indicator] at act
  exact act

/-- Zero spare against the 480+2H rank floor forces exact sizes 32 and 34
as well as equality in every star's visibility ceiling. -/
theorem zero_spare (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ a∈rs,a.u∈ks ∧ a.v∈ks)
    (tight : sumList (fun k => cap (tags rs k).length) ks ≤
      480+2*(major (fun f => (active rs f ks).length)).length) :
    (∀ k∈ks,weight (tags rs k)=cap (tags rs k).length) ∧
    ∀ f, (active rs f ks).length = base f+2*b2n (decide (34≤(active rs f ks).length)) := by
  let n := fun f => (active rs f ks).length
  let high := fun f => decide (34≤n f)
  have hs := local_saturation ks rs nd he cover (Nat.le_trans tight (Nat.le_add_right _ _))
  refine ⟨hs,?_⟩
  have lower (f : F) : base f+2*b2n (high f) ≤ n f := by
    by_cases z : f=0
    · subst f; by_cases large : 34≤n 0 <;> simp [base,high,b2n,large] <;> omega
    · have pos := Nat.pos_of_ne_zero (fun h => z (Fin.ext h))
      have full : 32≤n f := by
        obtain ⟨_,a,b⟩ := f16Mat_invertible f pos
        apply invertible_mat4_imDim_32 a b
        intro i; rw [←he]; exact InverseLeaf.selected_iota _ _ _ (active_cover rs f ks cover) i
      by_cases large : 34≤n f <;> simp [base,high,b2n,z,large] <;> omega
  have exactTotal := incidence_total ks rs nd
  have w := sum_congr ks _ _ hs
  have lowerTotal : sumList (fun f => base f+2*b2n (high f)) (finList 16) =
      480+2*(major n).length := by simp only [sumList_add,base_sum,sum_scale,high,count_indicator,major]
  have bound : sumList n (finList 16) ≤ sumList (fun f => base f+2*b2n (high f)) (finList 16) := by
    rw [lowerTotal]; exact Nat.le_trans (Nat.le_of_eq (exactTotal.trans w)) tight
  exact fun f => (point_eq (finList 16) _ _ (fun f _ => lower f) bound f (mem_finList _)).symm

/-- The requested leaf/plane incidence formula for H=4 or H=6. -/
theorem degree_two (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (high : F → Bool) (shape : ∀ k∈ks, (tags rs k).length≤2)
    (sat : ∀ k∈ks, weight (tags rs k)=cap (tags rs k).length)
    (hs : ∀ f, (active rs f ks).length=base f+2*b2n (high f))
    (t : F) (nt : 0<t.val)
    (HH : sumList (fun f => b2n (high f)) (finList 16)=4 ∨
      sumList (fun f => b2n (high f)) (finList 16)=6) :
    2*sumList (fun k => leaf t (tags rs k)) ks + sumList (fun k => joint t (tags rs k)) ks =
      8-sumList (fun f => b2n (high f)) (finList 16)/2 + on t (fun f => b2n (high f)) := by
  have w := physical ks rs nd high (fun _=>0) (fun k hk => Or.inl (shape k hk)) sat
    (fun f => by simpa only [base,Nat.add_zero] using hs f) t nt
  have no : sumList (fun k => quad (tags rs k)) ks=0 := by
    have eq := sum_congr ks (fun k => quad (tags rs k)) (fun _ => 0) (by
      intro k hk
      have small := shape k hk
      have ne : (tags rs k).length≠4 := by omega
      simp [quad,b2n,ne])
    simpa only [sumList_const,Nat.zero_mul] using eq
  have off : on t (fun _=>0)=0 := by simp [on,sumList_const]
  simp only [no,sumList_const,Nat.zero_mul,off,Nat.mul_zero,Nat.add_zero] at w
  rcases HH with hh|hh <;> rw [hh] at w ⊢ <;> omega

end Matmul4x4.Proofs.WalshEndpointIdentity
