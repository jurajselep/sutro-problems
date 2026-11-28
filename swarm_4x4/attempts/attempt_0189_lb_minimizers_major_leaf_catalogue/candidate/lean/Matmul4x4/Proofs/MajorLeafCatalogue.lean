import Matmul4x4.Proofs.MajorLeafTables

namespace Matmul4x4.Proofs.MajorLeafCatalogue
open MajorLeafTables CharacterRows InversePairingCharacter Pigeonhole
abbrev F := Fin 16
set_option maxRecDepth 8192
set_option maxHeartbeats 100000000

/-- Four nibbles, with bit f indicating that character f is major. -/
structure Major where
  q0 : F
  q1 : F
  q2 : F
  q3 : F

def block (m : Major) (k : Nibble) : F := #[m.q0,m.q1,m.q2,m.q3][k.val]?.getD 0

def has (m : Major) (f : F) : Bool :=
  (block m ⟨f.val/4, by have := f.isLt; omega⟩).val.testBit (f.val%4)

def size (m : Major) := pop4 m.q0.val + pop4 m.q1.val + pop4 m.q2.val + pop4 m.q3.val

def allowed (m : Major) : Nat :=
  cell 0 m.q0 &&& cell 1 m.q1 &&& cell 2 m.q2 &&& cell 3 m.q3

private theorem has_point (m : Major) (k j : Nibble) :
    has m (point k j) = (block m k).val.testBit j.val := by
  have v := j.isLt
  have h1 : (4*k.val + j.val) / 4 = k.val := by omega
  have h2 : (4*k.val + j.val) % 4 = j.val := by omega
  simp [has,point,h1,h2]

/-- Bit 16t+l is present exactly when all failures of this particular tag and
inverse functional lie in the major set. -/
theorem allowed_iff (m : Major) (t l : F) :
    (allowed m).testBit (16*t.val+l.val) = true ↔
      ∀ f : F, failed t l f = true → has m f = true := by
  have b : ∀ k : Nibble, ((cell k (block m k)).testBit (16*t.val+l.val) = true) ↔
      ∀ j : Nibble, failed t l (point k j) = true → has m (point k j) = true := by
    intro k
    simp only [cell_spec, decide_eq_true_eq, has_point]
  have z : ∀ k : Nibble, k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by decide
  simp only [allowed, Nat.testBit_and, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ f
    let k : Nibble := ⟨f.val/4, by have := f.isLt; omega⟩
    let j : Nibble := ⟨f.val%4, by omega⟩
    have hf : point k j = f := by apply Fin.ext; dsimp [point,k,j]; omega
    rw [←hf]
    apply (b k).mp _ j
    rcases z k with h|h|h|h <;> rw [h] <;> assumption
  · intro h
    exact ⟨⟨⟨(b 0).mpr (fun j => h _),(b 1).mpr (fun j => h _)⟩,(b 2).mpr (fun j => h _)⟩,(b 3).mpr (fun j => h _)⟩

private def word (pred : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (pred i).toNat + 2*word pred (i+1) n

private theorem word_bit (pred : Nat → Bool) (i n j : Nat) (hj : j<n) :
    (word pred i n).testBit j = pred (i+j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => cases h : pred i <;> simp [word,h,Nat.testBit_zero]
    | succ j =>
      rw [Nat.testBit_succ]
      have b : (pred i).toNat ≤ 1 := by cases pred i <;> decide
      have q : (word pred i (n+1))/2 = word pred (i+1) n := by change ((pred i).toNat + 2 * word pred (i+1) n)/2 = _; omega
      rw [q,ih _ _ (by omega)]
      congr 1; omega

private def hasMatch (allow : Nat) (t : Nat) := t != 0 && (allow >>> (16*t))%65536 != 0

def tags (m : Major) := word (hasMatch (allowed m)) 0 16

theorem eligible_iff (m : Major) (t : F) :
    (tags m).testBit t.val = true ↔ 0<t.val ∧ ∃ l : F, ∀ f : F, failed t l f = true → has m f = true := by
  rw [tags,word_bit _ _ _ _ t.isLt,Nat.zero_add]
  simp only [hasMatch, Bool.and_eq_true, bne_iff_ne]
  let n := ((allowed m) >>> (16*t.val))%65536
  have hb (l : F) : n.testBit l.val = (allowed m).testBit (16*t.val+l.val) := by
    change (((allowed m) >>> (16*t.val))%2^16).testBit l.val = _
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; simp [l.isLt]
  constructor
  · rintro ⟨ht,hn⟩
    have hsmall : n < 2^16 := Nat.mod_lt _ (by decide)
    have j : ∃ l : F, n.testBit l.val = true := by
      have nonzero : n ≠ 0 := hn
      have high : n.log2 < 16 := (Nat.log2_lt (by omega : n≠0)).mpr hsmall
      exact ⟨⟨n.log2,high⟩,Nat.testBit_log2 nonzero⟩
    obtain ⟨l,hl⟩ := j
    exact ⟨by omega,l,(allowed_iff m t l).mp ((hb l) ▸ hl)⟩
  · rintro ⟨ht,l,hl⟩
    have h := (hb l).trans ((allowed_iff m t l).mpr hl)
    exact ⟨by omega,fun hz => by change n=0 at hz; simp [hz] at h⟩

def points : List F := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
theorem points_eq_finList : points = finList 16 := by decide
theorem all_points : ∀ f : F, f ∈ points := by decide

def orthogonal (ts : Nat) := word (fun i => i != 0 && (ts &&& seen (Fin.ofNat 16 i)) == 0) 0 16
def weighted (ts : Nat) := word (fun i => pop (ts &&& seen (Fin.ofNat 16 i)) == 2) 0 16

theorem weighted_spec (ts : Nat) (f : F) : (weighted ts).testBit f.val =
    decide (pop (ts &&& seen f) = 2) := by
  rw [weighted,word_bit _ _ _ _ f.isLt,Nat.zero_add,Fin.ofNat_val_eq_self]
  by_cases h : pop (ts &&& seen f) = 2 <;> simp [h]

theorem weighted_nonzero (ts : Nat) (f : F) (hf : (weighted ts).testBit f.val = true) : 0<f.val := by
  by_cases z : f.val=0
  · have eq : f=0 := Fin.ext z
    subst f
    rw [weighted,word_bit _ _ _ _ (show (0:F).val < 16 by decide)] at hf
    have no : seen 0 = 0 := by decide
    change (pop (ts &&& seen 0) == 2) = true at hf
    simp [no,show pop 0=0 by decide] at hf
  · omega

private theorem symmetric : ∀ f t : F, charBit t f = charBit f t := by decide

/-- Every nonzero character selected by this word annihilates every eligible tag. -/
theorem orthogonal_spec (ts : Nat) (f : F) (hf : (orthogonal ts).testBit f.val = true) :
    0<f.val ∧ ∀ t : F, ts.testBit t.val = true → charBit f t = false := by
  rw [orthogonal,word_bit _ _ _ _ f.isLt,Nat.zero_add] at hf
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Fin.ofNat_val_eq_self] at hf
  refine ⟨by omega,?_⟩
  intro t ht
  have h := congrArg (fun x : Nat => x.testBit t.val) hf.2
  simpa [Nat.testBit_and,ht,seen_spec,symmetric f t] using h

theorem orthogonal_iff (ts : Nat) (f : F) : (orthogonal ts).testBit f.val = true ↔
    0<f.val ∧ ∀ t : F, ts.testBit t.val = true → charBit f t = false := by
  refine ⟨orthogonal_spec ts f,?_⟩
  rintro ⟨nz,blind⟩
  rw [orthogonal,word_bit _ _ _ _ f.isLt,Nat.zero_add]
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,Fin.ofNat_val_eq_self]
  refine ⟨by omega,Nat.eq_of_testBit_eq (fun i => ?_)⟩
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_cases inside : i<16
  · let t : F := ⟨i,inside⟩
    cases bit : ts.testBit i with
    | false => rfl
    | true =>
      change (true && (seen f).testBit t.val) = false
      rw [Bool.true_and,seen_spec,symmetric f t]
      exact blind t bit
  · have low : ∀ t : F, seen t < 2^16 := by decide
    have high : 2^16 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    simp [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (low f) high)]

private def nibbleOf (a b c d : Bool) : F :=
  ⟨a.toNat+2*b.toNat+4*c.toNat+8*d.toNat,by cases a <;> cases b <;> cases c <;> cases d <;> decide⟩
private theorem nibble_bit : ∀ (a b c d : Bool) (j : Nibble),
    (nibbleOf a b c d).val.testBit j.val = (#[a,b,c,d][j.val]?.getD false) := by decide
private theorem nibble_count : ∀ a b c d : Bool, pop4 (nibbleOf a b c d).val =
    a.toNat+b.toNat+c.toNat+d.toNat := by decide

def ofPredicate (p : F → Bool) : Major :=
  ⟨nibbleOf (p 0) (p 1) (p 2) (p 3),nibbleOf (p 4) (p 5) (p 6) (p 7),
   nibbleOf (p 8) (p 9) (p 10) (p 11),nibbleOf (p 12) (p 13) (p 14) (p 15)⟩

theorem size_ofPredicate (p : F → Bool) : size (ofPredicate p) = sumList (fun f => (p f).toNat) points := by
  simp only [size,ofPredicate,nibble_count,points,sumList_cons,sumList_nil]
  omega

theorem has_ofPredicate (p : F → Bool) (f : F) : has (ofPredicate p) f = p f := by
  have all : ∀ x : F, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 := by decide
  rcases all f with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst f <;>
    first | exact nibble_bit _ _ _ _ 0 | exact nibble_bit _ _ _ _ 1 | exact nibble_bit _ _ _ _ 2 | exact nibble_bit _ _ _ _ 3

end Matmul4x4.Proofs.MajorLeafCatalogue
