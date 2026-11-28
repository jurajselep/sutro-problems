import Matmul4x4.Proofs.FourMaskSound

namespace Matmul4x4.Proofs.FourMaskCheck
open Pigeonhole PhysicalEndpointCensus MatchingEndpoints FourMaskSound

structure Cert where
  exc : Nat
  probe : F
  pos : List F
  neg : List F
deriving Inhabited

def low (c : Cert) := 65534 ^^^ c.exc
def allF (g : F → Bool) := (finList 16).all g
private theorem getF {g : F → Bool} (h : allF g=true) (x : F) : g x=true :=
  List.all_eq_true.mp h x (mem_finList x)

def dark (c : Cert) := allF fun t => !(vmask t).testBit c.probe.val ||
  allF fun h => !(leafOK (low c) t h)
def leafBound (c : Cert) := allF fun t => t==0 ||
  decide (weight (vmask t) c.neg + 1 ≤ weight (vmask t) c.pos) ||
  allF fun h => !(leafOK (low c) t h)
def pairs (c : Cert) := allF fun t => allF fun u =>
  let v := vmask t ||| vmask u
  decide (weight v c.neg ≤ weight v c.pos) ||
  allF fun h => allF fun k => !(pairOK (low c) t h u k)
def check (c : Cert) : Bool :=
  decide (low c < 65536) && (if c.probe≠0 then dark c else
    ((c.pos.length==c.neg.length) && (c.pos++c.neg).all (fun f => (low c).testBit f.val) &&
      leafBound c && pairs c))

theorem sound (p : Nat) (vs : List Vertex) (a : Admissible p vs) (c : Cert)
    (ord : Ordinary vs (low c)) (checked : check c=true) : False := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨small,cert⟩ := checked
  have co := compatible p vs a (low c) small ord
  by_cases hp : c.probe≠0
  · rw [if_pos hp] at cert
    obtain ⟨l,mem,hit⟩ := SaturatedLeafCoverage.active_leaf p vs a c.probe (Nat.pos_of_ne_zero (fun h => hp (Fin.ext h)))
    have good := leaf_ok (co _ mem)
    have vt : (vmask l.1).testBit c.probe.val=true := by
      have h := support_at [l] c.probe
      simpa [support,hit] using h
    have v := getF (g := _) cert l.1
    simp only [vt,Bool.not_true,Bool.false_or] at v
    have miss := getF v l.2
    simp [good] at miss
  · rw [if_neg hp] at cert
    simp only [Bool.and_eq_true,beq_iff_eq] at cert
    obtain ⟨⟨⟨len,ordinary⟩,lc⟩,pc⟩ := cert
    apply balance p vs a c.pos c.neg len
    · intro f hf; exact (ord f (List.all_eq_true.mp ordinary _ (List.mem_append_left _ hf))).2
    · intro f hf; exact (ord f (List.all_eq_true.mp ordinary _ (List.mem_append_right _ hf))).2
    intro es hm
    obtain ⟨shape,nz⟩ := a.shape es hm
    rcases shape with one|two
    · obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp one
      have g := leaf_ok (co _ hm)
      have notzero : l.1 ≠ 0 := by intro eq; exact nz (by simp [eq])
      have lb := getF lc l.1
      simp only [show (l.1==0)=false by simpa using notzero, Bool.false_or,Bool.or_eq_true,
        decide_eq_true_eq] at lb
      rcases lb with yes|no
      · simpa [support,b2n] using yes
      · have miss := getF no l.2; simp [g] at miss
    · have split : ∃ l j, es=[l,j] := by
        cases es with
        | nil => contradiction
        | cons l tail =>
          have ht : tail.length=1 := by simpa using two
          obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp ht
          exact ⟨l,j,rfl⟩
      obtain ⟨l,j,rfl⟩ := split
      have g := pair_ok (co _ hm)
      have lb := getF (getF pc l.1) j.1
      simp only [Bool.or_eq_true,decide_eq_true_eq] at lb
      rcases lb with yes|no
      · simpa [support,b2n] using yes
      · have miss := getF (getF no l.2) j.2; simp [g] at miss

#print axioms sound
end Matmul4x4.Proofs.FourMaskCheck
