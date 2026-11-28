
def failureWord (t l : F) := (BitVec.ofBoolListLE ((finList 16).map (failed t l))).toNat
private theorem word_bit : ∀ t l f : F, (failureWord t l).testBit f.val = failed t l f := by decide
private theorem word_small : ∀ t l : F, failureWord t l<2^16 := by decide
private theorem present : ∀ t l : F, (failureWord t l, failures t l)∈choices t := by decide
private theorem vis : ∀ t : F, (finList 16).filter (fun f => charBit f t)=visible t := by decide

def best (h : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | a::xs => max (if a.1 &&& h=a.1 then a.2 else 0) (best h xs)

def score (h : Nat) (t : F) := best h (choices t)

private theorem best_mem (h m v : Nat) (xs : List (Nat × Nat)) (hm : (m,v)∈xs)
    (ok : m &&& h=m) : v ≤ best h xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp hm with e|e
    · subst a; simpa only [best,ok,ite_true] using Nat.le_max_left v (best h xs)
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

theorem score_upper (h : Nat) (t l : F) (ok : fits h t l=true) :
    failures t l ≤ score h t := by
  apply best_mem _ _ _ _ (present t l)
  apply Nat.eq_of_testBit_eq
  intro i; rw [Nat.testBit_and]
  by_cases hi : i<16
  · let f : F := ⟨i,hi⟩
    change ((failureWord t l).testBit f.val && high h f) = (failureWord t l).testBit f.val
    rw [word_bit]
    have hit := List.all_eq_true.mp ok f (mem_finList _)
    cases e : failed t l f <;> simp [e] at hit ⊢ <;> exact hit
  · have p : 2^16≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (word_small t l) p)]; rfl

def visibleCount (h : Nat) (t : F) := sumList (fun f => b2n (high h f)) (visible t)

theorem visible_correct (h : Nat) (t : F) : visibleCount h t=seen h t := by
  rw [visibleCount,←vis]
  unfold seen on
  generalize finList 16=fs
  induction fs with
  | nil => rfl
  | cons f fs ih => cases e : charBit f t <;> simp [e,ih]

/-- Both capacity computations depend solely on the high-set size and its
intersection with the eight visible characters of the fixed tag. -/
def capacity (h n q : Nat) (t : F) :=
  let w := 32+4*visibleCount h t
  let s := (w-(q+2*n))/8
  if q=0 ∧ 8*s+2*n=w ∧ s%2=1 then s-1 else s

theorem capacity_eq (h q : Nat) (t : F) :
    capacity h (totalH h) q t = if q=0 then pairedSlots h t else slots h q t := by
  by_cases z : q=0
  · subst q; simp [capacity,pairedSlots,slots,visible_correct]
  · simp [capacity,slots,z,visible_correct]

def room (h n q : Nat) := sumList (fun t : F =>
    if t≠0 ∧ 0<score h t then capacity h n q t else 0) (finList 16)

def over (h n q : Nat) := sumList (fun t : F => (score h t-2)*capacity h n q t) (finList 16)

end Matmul4x4.Proofs.WalshFastEnvelope
