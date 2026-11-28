import Matmul4x4.Proofs.EndpointInventory

namespace Matmul4x4.Proofs.EndpointCertificates
open Pigeonhole Algebra CharacterRows CharacterIntersection SharedEndpointLabels EndpointInventory

def selectors : List (Fin 16) := (finList 16).filter (fun f => decide (0 < f.val))

def baseline (high near : List (Fin 16)) (f : Fin 16) : Nat :=
  if f ∈ high then 34 else if f ∈ near then 33 else 32

def Admissible (high near : List (Fin 16)) (xs : List Label) : Prop :=
  ((∃ a, xs = [a] ∧ a.1 ≠ 0) ∨ ∃ a b, xs = [a,b]) ∧
  ∀ f : Fin 16, 0 < f.val → f ∉ high → f ∉ near →
    parity xs (matched f) = occupied f xs

theorem admissible {p d high near stars} (h : Valid p d high near stars) (xs) (hx : xs∈stars) :
    Admissible high near xs :=
  ⟨h.short xs hx, fun f hf hh hn => (h.low f hf hh hn).2 xs hx⟩

private theorem baseline_le {p d high near stars} (h : Valid p d high near stars)
    (f : Fin 16) (hf : f∈selectors) : baseline high near f ≤ occupancy stars f := by
  have pos := of_decide_eq_true (List.mem_filter.mp hf).2
  unfold baseline
  split
  · rename_i hh
    exact h.upper f hh
  split
  · rename_i hn
    rw [h.middle f hn]
    exact Nat.le_refl _
  · rename_i hh hn
    rw [(h.low f pos hh hn).1]
    exact Nat.le_refl _

private def sumI {α : Type} (xs : List α) (w : α → Int) :=
  (xs.map w).sum

private theorem sumI_add {α : Type} (xs : List α) (u v : α → Int) :
    sumI xs (fun x => u x + v x) = sumI xs u + sumI xs v := by
  induction xs <;> simp_all [sumI, Int.add_assoc, Int.add_left_comm]

private theorem sumI_swap {α β : Type} (xs : List α) (ys : List β) (w : α → β → Int) :
    sumI xs (fun x => sumI ys (w x)) = sumI ys (fun y => sumI xs (fun x => w x y)) := by
  induction xs with
  | nil =>
    change 0 = sumI ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      change 0 = 0 + sumI ys (fun _ => 0)
      rw [Int.zero_add, ← ih]
  | cons x xs ih =>
    change sumI ys (w x) + sumI xs (fun x => sumI ys (w x)) =
      sumI ys (fun y => w x y + sumI xs (fun x => w x y))
    rw [sumI_add, ih]

private theorem sumI_indicator {α : Type} (xs : List α) (keep : α → Bool) (w : Int) :
    sumI xs (fun x => if keep x then w else 0) = ((xs.filter keep).length : Int) * w := by
  induction xs with
  | nil => simp [sumI]
  | cons x xs ih =>
    change (if keep x then w else 0) + sumI xs (fun x => if keep x then w else 0) = _
    rw [ih]
    cases hx : keep x <;> simp [hx, Int.add_mul, Int.add_comm]

private theorem sumI_le {α : Type} (xs : List α) (u v : α → Int)
    (h : ∀ x∈xs, u x ≤ v x) : sumI xs u ≤ sumI xs v := by
  induction xs with
  | nil => simp [sumI]
  | cons x xs ih =>
    exact Int.add_le_add (h x (.head _)) (ih fun y hy => h y (.tail _ hy))

def score (vertex leafWeight : Int) (w : Fin 16 → Int) (xs : List Label) : Int :=
  vertex + (if leaf xs then leafWeight else 0) +
    sumI selectors (fun f => if occupied f xs then w f else 0)

def budget (p d : Nat) (high near : List (Fin 16)) (vertex leafWeight : Int)
    (w : Fin 16 → Int) : Int :=
  (d : Int)*vertex + ((2*(d-p) : Nat) : Int)*leafWeight +
    sumI selectors (fun f => (baseline high near f : Int)*w f)

/-- Soundness of integer separation against any physical endpoint inventory. -/
theorem integer_separator {p d high near stars} (h : Valid p d high near stars)
    (vertex leafWeight : Int) (w : Fin 16 → Int)
    (localNonneg : ∀ xs, Admissible high near xs → 0 ≤ score vertex leafWeight w xs)
    (highSign : ∀ f∈high, w f ≤ 0)
    (negative : budget p d high near vertex leafWeight w < 0) : False := by
  have nonneg := sumI_le stars (fun _ => 0) (score vertex leafWeight w)
    (fun xs hx => localNonneg xs (admissible h xs hx))
  have sumScore :
      sumI stars (score vertex leafWeight w) =
        (d : Int)*vertex + ((2*(d-p) : Nat) : Int)*leafWeight +
          sumI selectors (fun f => (occupancy stars f : Int)*w f) := by
    unfold score
    rw [sumI_add, sumI_add, sumI_swap]
    simp only [sumI_indicator, occupancy, h.leaves]
    have hc : stars.filter (fun _ => true) = stars :=
      List.filter_eq_self.mpr (fun _ _ => rfl)
    have hc' := sumI_indicator stars (fun _ => true) vertex
    simp only [hc, h.directions, ite_true] at hc'
    rw [hc']
  have compare := sumI_le selectors
    (fun f => (occupancy stars f : Int)*w f)
    (fun f => (baseline high near f : Int)*w f) (by
      intro f hf
      by_cases hh : f∈high
      · exact Int.mul_le_mul_of_nonpos_right (by exact_mod_cast baseline_le h f hf) (highSign f hh)
      have hz : baseline high near f = occupancy stars f :=
        if hn : f∈near then by simp [baseline, hh, hn, h.middle f hn]
        else by
          have pos := of_decide_eq_true (List.mem_filter.mp hf).2
          simp [baseline, hh, hn, (h.low f pos hh hn).1]
      rw [hz]; exact Int.le_refl _)
  have zero : sumI stars (fun _ => 0) = 0 := by
    simpa using sumI_indicator stars (fun _ => false) 0
  unfold budget at negative
  rw [zero, sumScore] at nonneg
  omega

private theorem sample_leaf :
    ∀ a b : Fin 16, (∀ f : Fin 16, 0<f.val → f ∉ ([1,2,3,4] : List (Fin 16)) →
      matched f (a,b) = visible f (a,b)) → visible 8 (a,b) = false := by
  set_option maxRecDepth 20000 in decide +kernel

/-- Both archived integer certificates at this selector assignment use the
same local test. The needed global inequality is stated in terms of counts. -/
theorem first_archived_certificate {p d : Nat} (stars : List (List Label))
    (h : Valid p d [1,2,3,4] [] stars)
    (negative : (d : Int) - ((2*(d-p) : Nat) : Int) < 32) : False := by
  let w : Fin 16 → Int := fun f => if f=8 then -1 else 0
  apply integer_separator h 1 (-1) w
  · intro xs hx
    obtain ⟨short,low⟩ := hx
    have sum : sumI selectors (fun f => if occupied f xs then w f else 0) =
        (if occupied 8 xs then -1 else 0) := by
      have one : ∀ f : Fin 16,
          (if occupied f xs then w f else 0) =
            (if f=8 then (if occupied 8 xs then -1 else 0) else 0) := by
        intro f
        by_cases h : f=8 <;> simp [w,h]
      simp only [one]
      have he : (selectors.filter (fun f => decide (f=8))).length = 1 := by decide
      rw [show (fun f : Fin 16 => if f=8 then (if occupied 8 xs then (-1 : Int) else 0) else 0) =
          (fun f => if decide (f=8) then (if occupied 8 xs then -1 else 0) else 0) by simp]
      rw [sumI_indicator, he]
      simp
    rw [score, sum]
    rcases short with ⟨⟨a,b⟩,rfl,_⟩ | ⟨a,b,rfl⟩
    · have v := sample_leaf a b (fun f hf hhi => by
        simpa only [parity_cons, parity_nil, bxor_false, occupied, List.any_cons,
          List.any_nil, Bool.or_false] using low f hf hhi (by simp))
      simp [leaf, occupied, v]
    · cases occupied 8 [a,b] <;> simp [leaf]
  · decide
  · have total : sumI selectors
        (fun f => (baseline [1,2,3,4] [] f : Int) * w f) = -32 := by decide
    unfold budget
    rw [total]
    omega

def visibilityCount (xs : List Label) : Nat :=
  sumList (fun f => b2n (occupied f xs)) selectors

def visibilityCap (xs : List Label) : Nat := if leaf xs then 8 else 12

private theorem local_cap {high near xs} (h : Admissible high near xs) :
    visibilityCount xs ≤ visibilityCap xs := by
  have sub : visibilityCount xs ≤ EndpointStarBudget.weight (xs.map Prod.fst) := by
    unfold visibilityCount selectors EndpointStarBudget.weight
    simp only [List.any_map]
    exact sumList_ge_filter _ _ _
  apply Nat.le_trans sub
  have cap := EndpointStarBudget.weight_le (xs.map Prod.fst)
  rcases h.1 with ⟨a,rfl,_⟩ | ⟨a,b,rfl⟩ <;>
    simpa [visibilityCap, leaf, EndpointStarBudget.cap] using cap

private theorem tight_visibility {p d high near stars} (h : Valid p d high near stars)
    (tight : sumList (baseline high near) selectors + 4*(2*(d-p)) = 12*d) :
    (∀ f∈selectors, occupancy stars f = baseline high near f) ∧
    ∀ xs∈stars, visibilityCount xs = visibilityCap xs := by
  have caps (xs : List Label) : visibilityCap xs + 4*b2n (leaf xs) = 12 := by
    cases e : leaf xs <;> simp [visibilityCap, b2n, e]
  have sc : sumList visibilityCap stars + 4*(2*(d-p)) = 12*d := by
    have scale : sumList (fun xs => 4*b2n (leaf xs)) stars =
        4*sumList (fun xs => b2n (leaf xs)) stars := by
      clear h
      induction stars with
      | nil => rfl
      | cons x xs ih => simp only [sumList_cons, ih, Nat.mul_add]
    have eq : (fun xs => visibilityCap xs + 4*b2n (leaf xs)) = (fun _ => 12) :=
      funext caps
    have r := congrArg (fun fn => sumList fn stars) eq
    simpa only [sumList_add, scale, GlobalEndpointBudget.count_indicator, h.leaves,
      sumList_const, h.directions] using r
  have sl := sumList_le _ _ selectors (baseline_le h)
  have sr := sumList_le _ _ stars (fun xs hs => local_cap (admissible h xs hs))
  have swap : sumList visibilityCount stars = sumList (occupancy stars) selectors := by
    unfold visibilityCount occupancy
    rw [EndpointStarBudget.swap]
    simp only [GlobalEndpointBudget.count_indicator]
  have eq : sumList (baseline high near) selectors = sumList visibilityCap stars :=
    Nat.add_right_cancel (tight.trans sc.symm)
  have upper : sumList (occupancy stars) selectors ≤ sumList (baseline high near) selectors :=
    Nat.le_trans (swap ▸ sr) (Nat.le_of_eq eq.symm)
  have lower : sumList visibilityCap stars ≤ sumList visibilityCount stars := by
    rw [swap, ← eq]
    exact sl
  exact ⟨fun f hf => (EndpointStarBudget.point_eq selectors _ _ (baseline_le h) upper f hf).symm,
    EndpointStarBudget.point_eq stars _ _ (fun xs hs => local_cap (admissible h xs hs)) lower⟩

def odd (n : Nat) : Bool := decide (n % 2 = 1)

private theorem parity_count {α : Type} (xs : List α) (f : α → Bool) :
    parity xs f = odd (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [parity_cons, ih]
    cases ha : f a with
    | false => simp [ha, false_bxor]
    | true =>
      simp only [List.filter_cons, ha, ite_true, List.length_cons, odd]
      generalize hn : (xs.filter f).length = n
      have residue : n%2 < 2 := Nat.mod_lt _ (by decide)
      cases he : decide (n%2=1) <;> simp only [bxor]
      · have h := of_decide_eq_false he
        apply Eq.symm
        apply decide_eq_true
        omega
      · have h := of_decide_eq_true he
        apply Eq.symm
        apply decide_eq_false
        omega

def binaryScore (v l : Bool) (w : Fin 16 → Bool) (q : Label → Bool)
    (xs : List Label) : Bool :=
  bxor (bxor v (l && leaf xs))
    (bxor (parity selectors (fun f => w f && occupied f xs)) (parity xs q))

/-- Soundness of the binary certificates when the total visibility reaches the
degree-one/two ceiling. The label term cancels by exact endpoint balance. -/
theorem binary_separator {p d high near stars} (h : Valid p d high near stars)
    (v l : Bool) (w : Fin 16 → Bool) (q : Label → Bool)
    (tight : sumList (baseline high near) selectors + 4*(2*(d-p)) = 12*d)
    (localZero : ∀ xs, Admissible high near xs → visibilityCount xs = visibilityCap xs →
      binaryScore v l w q xs = false)
    (oddBudget : bxor (bxor (v && odd d) (l && odd (2*(d-p))))
      (parity selectors (fun f => w f && odd (baseline high near f))) = true) : False := by
  obtain ⟨size,localTight⟩ := tight_visibility h tight
  have allZero : parity stars (binaryScore v l w q) = false :=
    (parity_congr stars (fun xs hx => localZero xs (admissible h xs hx) (localTight xs hx))).trans
      (parity_false stars)
  have vcount : parity stars (fun _ => v) = (v && odd d) := by
    cases v
    · simp
    · rw [parity_count]
      have all : stars.filter (fun _ => true) = stars :=
        List.filter_eq_self.mpr (fun _ _ => rfl)
      simp [all, h.directions]
  have lcount : parity stars (fun xs => l && leaf xs) = (l && odd (2*(d-p))) := by
    rw [show (fun xs : List Label => l && leaf xs) = (fun xs => leaf xs && l) from
      funext (fun _ => Bool.and_comm _ _), parity_and, parity_count, h.leaves, Bool.and_comm]
  have ocount : parity stars (fun xs => parity selectors (fun f => w f && occupied f xs)) =
      parity selectors (fun f => w f && odd (baseline high near f)) := by
    rw [parity_swap]
    apply parity_congr
    intro f hf
    calc
      _ = (odd (occupancy stars f) && w f) := by
        simp only [Bool.and_comm (w f)]
        rw [parity_and, parity_count]
        rfl
      _ = _ := by rw [size f hf, Bool.and_comm]
  change parity stars (fun xs => bxor (bxor v (l && leaf xs))
    (bxor (parity selectors (fun f => w f && occupied f xs)) (parity xs q))) = false at allZero
  simp only [parity_xor, vcount, lcount, ocount, h.balance q, bxor_false] at allZero
  rw [oddBudget] at allZero
  contradiction

/-- A concrete archive case is excluded on the same physical inventory
used to compute its direction and product counts. -/
theorem archived_four_high (stars : List (List Label)) :
    (Valid 37 48 [1,2,3,4] [] stars ∨ Valid 38 46 [1,2,3,4] [] stars) → False := by
  rintro (h | h) <;> exact first_archived_certificate stars h (by decide)

/-- Once a finite replay establishes exclusion for each profile, this theorem
lifts it to the program cost without changing the exact physical product list. -/
theorem lower_bound_of_certificates
    (exclude : ∀ (p d : Nat) (high near : List (Fin 16)) (stars : List (List Label)),
      (p,0,d,0,0,high.length,near.length) ∈ Cap448Physical.joinedProfiles →
      Valid p d high near stars → False)
    (p : Matmul4x4.Spec.Program) (hv : Matmul4x4.Spec.ValidMatmul4x4 p) : 449 ≤ p.cost := by
  by_cases cap : p.cost ≤ 448
  · obtain ⟨rs,ks,_,profile,inventory⟩ := cap448_inventory p hv cap
    exact False.elim (exclude rs.length ks.length _ _ _ profile inventory)
  · omega

#print axioms binary_separator
#print axioms integer_separator
#print axioms archived_four_high
#print axioms lower_bound_of_certificates
end Matmul4x4.Proofs.EndpointCertificates
