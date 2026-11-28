import Matmul4x4.Proofs.WalshEndpointIdentity
import Matmul4x4.Proofs.LeafEndpointProfile

namespace Matmul4x4.Proofs.WalshEnvelope
open Pigeonhole Algebra CharacterRows EndpointStarBudget GlobalEndpointBudget TaggedAdjacency
open WalshEndpointIdentity

def high (mask : Nat) (f : F) := mask.testBit f.val
def totalH (mask : Nat) := sumList (fun f => b2n (high mask f)) (finList 16)
def seen (mask : Nat) (t : F) := on t (fun f => b2n (high mask f))
def slots (mask Q : Nat) (t : F) := (32+4*seen mask t-(Q+2*totalH mask))/8

def fits (mask : Nat) (t l : F) :=
  (finList 16).all (fun f => !(InversePairingCharacter.failed t l f) || high mask f)
def allowed (mask : Nat) (t : F) := (finList 16).any (fits mask t)

private def best (xs : List F) (w : F → Nat) := xs.foldr (fun l acc => max (w l) acc) 0
def maxFail (mask : Nat) (t : F) :=
  best (finList 16) (fun l => if fits mask t l then InversePairingCharacter.failures t l else 0)

private theorem best_le (xs : List F) (w : F → Nat) (l : F) (h : l∈xs) : w l≤best xs w := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp h with e|hm
    · subst a; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

theorem functional_le (mask : Nat) (t l : F) (ok : fits mask t l=true) :
    InversePairingCharacter.failures t l ≤ maxFail mask t := by
  have h := best_le (finList 16)
    (fun k => if fits mask t k then InversePairingCharacter.failures t k else 0) l (mem_finList _)
  simpa only [maxFail,ok,ite_true] using h

/-- Every leaf pays the common price r. Only the excess above that price needs
an individual tag multiplicity allowance. -/
def ceiling (mask Q L r : Nat) := r*L+sumList (fun t =>
  (maxFail mask t-r)*slots mask Q t) (finList 16)

theorem clip (mask Q L r : Nat) (counts : F → Nat)
    (lim : ∀ t, counts t ≤ slots mask Q t) (n : sumList counts (finList 16)=L) :
    sumList (fun t => maxFail mask t*counts t) (finList 16) ≤ ceiling mask Q L r := by
  have h := sumList_le (fun t => maxFail mask t*counts t)
    (fun t => r*counts t + (maxFail mask t-r)*slots mask Q t) (finList 16) (by
      intro t _
      have one := Nat.mul_le_mul_right (counts t) (show maxFail mask t ≤ r+(maxFail mask t-r) by omega)
      have two := Nat.mul_le_mul_left (maxFail mask t-r) (lim t)
      rw [Nat.add_mul] at one
      omega)
  simpa only [sumList_add,sum_scale,n,ceiling] using h

private theorem sum_swap_eq {V : Type} (xs : List V) (tag : V → F) (w : F → Nat) :
    sumList (fun x => w (tag x)) xs =
      sumList (fun t => w t*((xs.filter (fun x => tag x==t)).length)) (finList 16) := by
  induction xs with
  | nil => simp [sumList_const]
  | cons x xs ih =>
    rw [sumList_cons,ih]
    have pt (t : F) : w t*(List.filter (fun y => tag y==t) (x::xs)).length =
        (if tag x=t then w t else 0)+w t*(xs.filter (fun y => tag y==t)).length := by
      by_cases e : tag x=t <;> simp [e,Nat.mul_add,Nat.add_comm]
    simp only [pt,sumList_add]
    have one (ys : List F) : sumList (fun t => if tag x=t then w t else 0) ys = ys.count (tag x)*w (tag x) := by
      induction ys with
      | nil => simp
      | cons t ys ih =>
        rw [sumList_cons,ih]
        by_cases e : tag x=t
        · subst t; simp [Nat.add_mul,Nat.add_comm]
        · simp [e,Ne.symm e]
    rw [one,List.nodup_iff_count_of_mem.mp (show (finList 16).Nodup by decide) _ (mem_finList _),Nat.one_mul]

variable [DecidableEq LinVec]

theorem physical_slots (ks : List LinVec) (rs : List Row) (nd : ks.Nodup) (mask Q : Nat)
    (shape : ∀ k∈ks, (tags rs k).length≤2 ∨ (tags rs k).length=4)
    (sat : ∀ k∈ks, weight (tags rs k)=cap (tags rs k).length)
    (hs : ∀ f, (active rs f ks).length = base f + 2*b2n (high mask f))
    (hq : sumList (fun k => quad (tags rs k)) ks=Q) (t : F) (nt : 0<t.val) :
    sumList (fun k => leaf t (tags rs k)) ks ≤ slots mask Q t := by
  have nh := physical ks rs nd (high mask) (fun _=>0) shape sat
    (fun f => by simpa only [base,Nat.add_zero] using hs f) t nt
  have off : on t (fun _=>0)=0 := by simp [on,sumList_const]
  simp only [sumList_const,Nat.zero_mul,Nat.add_zero,off,Nat.mul_zero,hq] at nh
  change 8*_ + 4*_+Q+2*totalH mask=32+4*seen mask t at nh
  unfold slots
  omega

private theorem leaf_label (ks : List LinVec) (rs : List Row) (x : LinVec)
    (hx : x∈AllLeafFailures.leaves rs ks) :
    0<(AllLeafFailures.label rs x).tag.val ∧ tags rs x=[(AllLeafFailures.label rs x).tag] := by
  obtain ⟨_,l,spec⟩ := (AllLeafFailures.mem_leaves rs ks x).mp hx
  have eq := AllLeafFailures.label_eq rs x l spec
  obtain ⟨pos,_,pre,r,post,hr,ht,ori,_⟩ := spec
  have data := (AllLeafFailures.operational_leaf rs ks x).mp hx
  have len : (tags rs x).length=1 := (ContractedEndpointBudget.degree_eq rs x).trans data.2.1
  obtain ⟨u,hu⟩ := List.length_eq_one_iff.mp len
  have mem := (ContractedEndpointBudget.tag_iff rs x l.tag).mpr
    ⟨r,hr ▸ List.mem_append_right _ (.head _),ht,ori.elim (fun o => Or.inl o.1) (fun o => Or.inr o.2)⟩
  rw [hu] at mem
  have e : l.tag=u := by simpa using mem
  exact ⟨eq ▸ pos,by rw [eq,e,hu]⟩

/-- Total genuine failures in this pencil. The product tag and its inverse
functional are fixed per leaf as in the physical characterization of attempt 187. -/
noncomputable def events (ks : List LinVec) (rs : List Row) :=
  sumList (fun x => let l := AllLeafFailures.label rs x
    InversePairingCharacter.failures l.tag (InversePairingCharacter.functional x l.partner))
    (AllLeafFailures.leaves rs ks)

private theorem physical_data (ks : List LinVec) (rs : List Row) (nd : ks.Nodup) (mask Q : Nat)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f))
    (cover : ∀ a∈rs,a.u∈ks ∧ a.v∈ks)
    (shape : ∀ k∈ks, (tags rs k).length≤2 ∨ (tags rs k).length=4)
    (sat : ∀ k∈ks, weight (tags rs k)=cap (tags rs k).length)
    (hs : ∀ f, (active rs f ks).length = base f + 2*b2n (high mask f))
    (hq : sumList (fun k => quad (tags rs k)) ks=Q) :
    let ls := AllLeafFailures.leaves rs ks
    let tag := fun x => (AllLeafFailures.label rs x).tag
    (∀ x∈ls, fits mask (tag x)
      (InversePairingCharacter.functional x (AllLeafFailures.label rs x).partner)=true) ∧
    (∀ t, (ls.filter (fun x => tag x==t)).length ≤ slots mask Q t) := by
  let ls := AllLeafFailures.leaves rs ks
  let tag := fun x => (AllLeafFailures.label rs x).tag
  let counts := fun t : F => (ls.filter (fun x => tag x==t)).length
  have ok (x) (hx : x∈ls) : fits mask (tag x)
      (InversePairingCharacter.functional x (AllLeafFailures.label rs x).partner)=true := by
    apply List.all_eq_true.mpr
    intro f _
    cases hm : InversePairingCharacter.failed (tag x) (InversePairingCharacter.functional x
      (AllLeafFailures.label rs x).partner) f with
    | false => rfl
    | true =>
      have fail : AllLeafFailures.fails rs f x=true := by
        simpa only [AllLeafFailures.fails,tag,InversePairingCharacter.failed,
          InversePairingCharacter.pairing_as_character] using hm
      obtain ⟨nz,sz⟩ := AllLeafFailures.fail_excess rs ks f x he cover hx fail
      rw [hs f] at sz
      have ne : f≠0 := fun e => Nat.lt_irrefl 0 (by simpa only [e,Fin.val_zero] using nz)
      cases hh : high mask f <;> simp [base,ne,hh,b2n] at sz ⊢
  have lim (t : F) : counts t ≤ slots mask Q t := by
    by_cases z : t=0
    · subst t
      have off : ls.filter (fun x => tag x==0)=[] := List.filter_eq_nil_iff.mpr (by
        intro x hx eq
        have ht := (leaf_label ks rs x hx).1
        have e : (AllLeafFailures.label rs x).tag=0 := beq_iff_eq.mp eq
        simp [e] at ht)
      simp [counts,off]
    · have sub : ls.filter (fun x => tag x==t) ⊆ ks.filter (fun x => tags rs x==[t]) := by
        intro x hx
        obtain ⟨hm,hb⟩ := List.mem_filter.mp hx
        have en : tag x=t := beq_iff_eq.mp hb
        exact List.mem_filter.mpr ⟨((AllLeafFailures.mem_leaves rs ks x).mp hm).1,
          beq_iff_eq.mpr ((leaf_label ks rs x hm).2.trans (congrArg (fun a => [a]) en))⟩
      have bound := (List.filter_sublist.nodup (AllLeafFailures.leaves_nodup rs ks)).length_le_of_subset sub
      have lim' := physical_slots ks rs nd mask Q shape sat hs hq t (Nat.pos_of_ne_zero (fun h => z (Fin.ext h)))
      simp only [leaf,count_indicator] at lim'
      exact Nat.le_trans bound lim'
  exact ⟨ok,lim⟩

def eligibleLimit (mask Q : Nat) := sumList (fun t : F =>
  if t≠0 ∧ allowed mask t=true then slots mask Q t else 0) (finList 16)

theorem eligible_leaves (ks : List LinVec) (rs : List Row) (nd : ks.Nodup) (mask Q : Nat)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f))
    (cover : ∀ a∈rs,a.u∈ks ∧ a.v∈ks)
    (shape : ∀ k∈ks, (tags rs k).length≤2 ∨ (tags rs k).length=4)
    (sat : ∀ k∈ks, weight (tags rs k)=cap (tags rs k).length)
    (hs : ∀ f, (active rs f ks).length = base f + 2*b2n (high mask f))
    (hq : sumList (fun k => quad (tags rs k)) ks=Q) :
    (AllLeafFailures.leaves rs ks).length ≤ eligibleLimit mask Q := by
  let ls := AllLeafFailures.leaves rs ks
  let tag := fun x => (AllLeafFailures.label rs x).tag
  let counts := fun t : F => (ls.filter (fun x => tag x==t)).length
  obtain ⟨ok,lim⟩ := physical_data ks rs nd mask Q he cover shape sat hs hq
  have mass := sum_swap_eq ls tag (fun _=>1)
  simp only [sumList_const,Nat.one_mul] at mass
  rw [mass]
  apply sumList_le
  intro t _
  by_cases possible : t≠0 ∧ allowed mask t=true
  · rw [ite_eq_left possible]; exact lim t
  · have none : ls.filter (fun x => tag x==t)=[] := List.filter_eq_nil_iff.mpr (by
      intro x hx hb
      have eq : tag x=t := beq_iff_eq.mp hb
      have pos : 0<(tag x).val := (leaf_label ks rs x hx).1
      have ne : tag x≠0 := fun h => Nat.lt_irrefl 0 (by simpa only [h,Fin.val_zero] using pos)
      exact possible ⟨eq ▸ ne, eq ▸ List.any_eq_true.mpr ⟨_,mem_finList _,ok x hx⟩⟩)
    simp [none,possible]

theorem physical_ceiling (ks : List LinVec) (rs : List Row) (nd : ks.Nodup) (mask Q r : Nat)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f))
    (cover : ∀ a∈rs,a.u∈ks ∧ a.v∈ks)
    (shape : ∀ k∈ks, (tags rs k).length≤2 ∨ (tags rs k).length=4)
    (sat : ∀ k∈ks, weight (tags rs k)=cap (tags rs k).length)
    (hs : ∀ f, (active rs f ks).length = base f + 2*b2n (high mask f))
    (hq : sumList (fun k => quad (tags rs k)) ks=Q) :
    events ks rs ≤ ceiling mask Q (AllLeafFailures.leaves rs ks).length r := by
  let ls := AllLeafFailures.leaves rs ks
  let tag := fun x => (AllLeafFailures.label rs x).tag
  let counts := fun t : F => (ls.filter (fun x => tag x==t)).length
  obtain ⟨ok,lim⟩ := physical_data ks rs nd mask Q he cover shape sat hs hq
  have mass : sumList counts (finList 16)=ls.length := by
    have z := sum_swap_eq ls tag (fun _=>1)
    simpa only [Nat.one_mul,sumList_const,counts] using z.symm
  have first := sumList_le (fun x => let l := AllLeafFailures.label rs x
      InversePairingCharacter.failures l.tag (InversePairingCharacter.functional x l.partner))
    (fun x => maxFail mask (tag x)) ls (fun x hx => functional_le _ _ _ (ok x hx))
  exact Nat.le_trans first (Nat.le_trans (Nat.le_of_eq (sum_swap_eq ls tag (maxFail mask))) (clip mask Q _ r counts lim mass))

end Matmul4x4.Proofs.WalshEnvelope
