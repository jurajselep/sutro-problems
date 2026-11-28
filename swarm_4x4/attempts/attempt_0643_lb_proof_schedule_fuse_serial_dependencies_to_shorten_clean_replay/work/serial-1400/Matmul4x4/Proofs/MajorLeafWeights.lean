import Matmul4x4.Proofs.MajorLeafCellCheck
import Matmul4x4.Proofs.InversePairingCharacter

section
namespace Matmul4x4.Proofs.MajorLeafTables
open CharacterRows InversePairingCharacter
set_option maxRecDepth 8192
set_option maxHeartbeats 100000000

private theorem vtable : ∀ t f : F, (FourMaskSound.vmask t).testBit f.val = charBit f t := by decide
private theorem dtable : ∀ l f : F, (FourMaskSound.dmask l).testBit f.val = charBit l (inverseCode f) := by decide

theorem cell_spec : ∀ (k : Nibble) (b t l : F),
    (cell k b).testBit (16*t.val+l.val) = decide (∀ j : Nibble,
      failed t l (point k j) = true → b.val.testBit j.val = true) := by
  intro k b t l
  rw [cell_word, decide_eq_decide]
  simp only [wordFailure, vtable, dtable, failed]

/-- The bit at f is its pairing with this tag. -/
theorem seen_spec : ∀ (t f : F), (seen t).testBit f.val = charBit f t := by decide

end Matmul4x4.Proofs.MajorLeafTables
end

section
namespace Matmul4x4.Proofs.MajorLeafCatalogue
open MajorLeafTables CharacterRows InversePairingCharacter Pigeonhole
set_option maxRecDepth 8192
set_option maxHeartbeats 100000000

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

theorem all_points : ∀ f : F, f ∈ points := by decide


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
end

section
namespace Matmul4x4.Proofs.MajorLeafWeights
open MajorLeafTables MajorLeafCatalogue CharacterRows Pigeonhole
abbrev F := Fin 16
set_option maxRecDepth 8192

private theorem nib : ∀ k : F, pop4 k.val = (k.val.testBit 0).toNat +
    (k.val.testBit 1).toNat + (k.val.testBit 2).toNat + (k.val.testBit 3).toNat := by decide
private theorem nib_spec (n : Nat) : pop4 n = (n.testBit 0).toNat +
    (n.testBit 1).toNat + (n.testBit 2).toNat + (n.testBit 3).toNat := by
  exact (show pop4 n = pop4 (n % 16) by simp [pop4]).trans (by
    have hs := nib ⟨n % 16,Nat.mod_lt _ (by decide)⟩
    change pop4 (n%16) = _ at hs
    simp only [show (16:Nat)=2^4 by decide,Nat.testBit_mod_two_pow] at hs
    exact hs)

/-- Population count equals a sum over the actual sixteen binary characters. -/
theorem pop_spec (n : Nat) : pop n = sumList (fun f : F => (n.testBit f.val).toNat) points := by
  simp only [pop,nib_spec,Nat.testBit_shiftRight,points,sumList_cons,sumList_nil,Fin.isValue]
  change ((n.testBit 0).toNat + (n.testBit 1).toNat + (n.testBit 2).toNat + (n.testBit 3).toNat) + ((n.testBit 4).toNat + (n.testBit 5).toNat + (n.testBit 6).toNat + (n.testBit 7).toNat) + ((n.testBit 8).toNat + (n.testBit 9).toNat + (n.testBit 10).toNat + (n.testBit 11).toNat) + ((n.testBit 12).toNat + (n.testBit 13).toNat + (n.testBit 14).toNat + (n.testBit 15).toNat) = (n.testBit 0).toNat + ((n.testBit 1).toNat + ((n.testBit 2).toNat + ((n.testBit 3).toNat + ((n.testBit 4).toNat + ((n.testBit 5).toNat + ((n.testBit 6).toNat + ((n.testBit 7).toNat + ((n.testBit 8).toNat + ((n.testBit 9).toNat + ((n.testBit 10).toNat + ((n.testBit 11).toNat + ((n.testBit 12).toNat + ((n.testBit 13).toNat + ((n.testBit 14).toNat + ((n.testBit 15).toNat + (0))))))))))))))))
  omega

private theorem swap {α β} (xs : List α) (ys : List β) (g : α → β → Nat) :
    sumList (fun y => sumList (fun x => g x y) xs) ys = sumList (fun x => sumList (g x) ys) xs := by
  induction xs with
  | nil => simp [sumList_const]
  | cons x xs ih => simp only [sumList_cons, sumList_add, ih]

def leafAt (f : F) (t : F) := (charBit f t).toNat
def pairAt (f : F) (tu : F × F) := (charBit f tu.1 || charBit f tu.2).toNat

private theorem mul_sum {α} (k : Nat) (a : List α) (g : α → Nat) :
    k * sumList g a = sumList (fun x => k*g x) a := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [Nat.mul_add,ih]

private theorem bool_product (a b : Bool) : (a && b).toNat = a.toNat*b.toNat := by cases a <;> cases b <;> decide

/-- The weighted rank demand can be added over a shared list of degree-one
and degree-two vertices, including repeated and zero tags. -/
theorem weighted_count (cut : Nat) (leaves : List F) (pairs : List (F×F))
    (rank : ∀ f : F, cut.testBit f.val = true →
      32 ≤ sumList (leafAt f) leaves + sumList (pairAt f) pairs)
    (leaf : ∀ t ∈ leaves, pop (cut &&& seen t) ≤ 4)
    (pair : ∀ t u : F, pop (cut &&& (seen t ||| seen u)) ≤ 9) :
    32*pop cut ≤ 4*leaves.length + 9*pairs.length := by
  have lc (t : F) : sumList (fun f : F => (cut.testBit f.val).toNat*leafAt f t) points =
      pop (cut &&& seen t) := by simp only [pop_spec,Nat.testBit_and,seen_spec,bool_product,leafAt]
  have pc (tu : F×F) : sumList (fun f : F => (cut.testBit f.val).toNat*pairAt f tu) points =
      pop (cut &&& (seen tu.1 ||| seen tu.2)) := by
    simp only [pop_spec,Nat.testBit_and,Nat.testBit_or,seen_spec,bool_product,pairAt]
  rw [pop_spec,mul_sum]
  have ineq := sumList_le (fun f : F => 32*(cut.testBit f.val).toNat)
    (fun f : F => (cut.testBit f.val).toNat*(sumList (leafAt f) leaves + sumList (pairAt f) pairs)) points (by
      intro f _
      cases h : cut.testBit f.val <;> simp [h,rank f])
  simp only [Nat.mul_add,mul_sum,sumList_add] at ineq
  rw [swap leaves points,swap pairs points] at ineq
  simp only [lc,pc] at ineq
  have l := sumList_le _ (fun _ => 4) leaves leaf
  have p := sumList_le (fun tu : F×F => pop (cut &&& (seen tu.1 ||| seen tu.2))) (fun _ => 9) pairs (fun tu _ => pair tu.1 tu.2)
  rw [sumList_const] at l p
  omega

end Matmul4x4.Proofs.MajorLeafWeights
end
