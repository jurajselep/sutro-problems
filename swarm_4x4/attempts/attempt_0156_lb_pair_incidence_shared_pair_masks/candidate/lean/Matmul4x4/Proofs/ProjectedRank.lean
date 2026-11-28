import Matmul4x4.Proofs.Pigeonhole

namespace Matmul4x4.Proofs.ProjectedRank

open Pigeonhole

abbrev Image (f : A → B) := {y : B // ∃ x, f x = y}
abbrev Kernel (B : XorMod W) (f : V → W) := {x : V // f x = B.zero}
abbrev Loss (B : XorMod W) (f : V → W) (g : A → V) :=
  {x : V // f x = B.zero ∧ ∃ a, g a = x}

private theorem add_right_cancel (M : XorMod V) {x y z : V}
    (h : M.add x z = M.add y z) : x = y := by
  simpa only [M.add_assoc, M.add_self, M.add_zero]
    using congrArg (fun w => M.add w z) h

/-- Each image fiber is encoded by its difference from a chosen point in that fiber.
    Only the kernel inside the incoming image is charged. -/
theorem image_split
    (A : XorMod X) (B : XorMod V) (C : XorMod W)
    (f : V → W) (g : X → V)
    (hf : ∀ a b, f (B.add a b) = C.add (f a) (f b))
    (hg : ∀ a b, g (A.add a b) = B.add (g a) (g b)) :
    ∃ e : Image g → Image (f ∘ g) × Loss C f g, Function.Injective e := by
  classical
  let proj (x : Image g) : Image (f ∘ g) :=
    ⟨f x.val, by obtain ⟨a, ha⟩ := x.property; exact ⟨a, congrArg f ha⟩⟩
  let base (y : Image (f ∘ g)) : X := Classical.choose y.property
  have hb (y : Image (f ∘ g)) : f (g (base y)) = y.val :=
    Classical.choose_spec y.property
  let diff (x : Image g) : Loss C f g :=
    ⟨B.add x.val (g (base (proj x))), by
      constructor
      · rw [hf, hb]; exact C.add_self _
      · obtain ⟨a, ha⟩ := x.property
        exact ⟨A.add a (base (proj x)), by rw [hg, ha]⟩⟩
  refine ⟨fun x => (proj x, diff x), ?_⟩
  intro x y h
  have hp : proj x = proj y := congrArg Prod.fst h
  have hd := congrArg (fun p : Image (f ∘ g) × Loss C f g => p.2.val) h
  change B.add x.val (g (base (proj x))) = B.add y.val (g (base (proj y))) at hd
  rw [hp] at hd
  exact Subtype.ext (add_right_cancel B hd)

/-- The part of the loss visible on the inactive coordinates lies in the image of
    the projected graph. The residual term is the kernel on the active coordinates. -/
theorem loss_split
    (B : XorMod V) (C : XorMod W) (J : XorMod Y)
    (u : V → W) (g : X → V) (pr : V → Y)
    (hu : ∀ a b, u (B.add a b) = C.add (u a) (u b))
    (hp : ∀ a b, pr (B.add a b) = J.add (pr a) (pr b)) :
    ∃ e : Loss C u g → Image (pr ∘ g) ×
      {x : V // u x = C.zero ∧ pr x = J.zero}, Function.Injective e := by
  classical
  let proj (x : Loss C u g) : Image (pr ∘ g) :=
    ⟨pr x.val, by obtain ⟨a, ha⟩ := x.property.2; exact ⟨a, congrArg pr ha⟩⟩
  let base (y : Image (pr ∘ g)) : V :=
    if h : ∃ x : Loss C u g, proj x = y then (Classical.choose h).val else B.zero
  have hb (x : Loss C u g) :
      u (base (proj x)) = C.zero ∧ pr (base (proj x)) = pr x.val := by
    have h : ∃ z, proj z = proj x := ⟨x, rfl⟩
    simp only [base, dite_eq_left h]
    exact ⟨(Classical.choose h).property.1,
      congrArg Subtype.val (Classical.choose_spec h)⟩
  let diff (x : Loss C u g) : {z : V // u z = C.zero ∧ pr z = J.zero} :=
    ⟨B.add x.val (base (proj x)), by
      constructor
      · rw [hu, (hb x).1, x.property.1, C.add_zero]
      · rw [hp, (hb x).2, J.add_self]⟩
  refine ⟨fun x => (proj x, diff x), ?_⟩
  intro x y h
  have hh : proj x = proj y := congrArg Prod.fst h
  have hd := congrArg (fun p : Image (pr ∘ g) ×
    {z : V // u z = C.zero ∧ pr z = J.zero} => p.2.val) h
  change B.add x.val (base (proj x)) = B.add y.val (base (proj y)) at hd
  rw [hh] at hd
  exact Subtype.ext (add_right_cancel B hd)

private theorem fin_card {n m : Nat} (e : Fin n → Fin m) (he : Function.Injective e) :
    n ≤ m := by
  let g (i : Nat) := if h : i < n then (e ⟨i,h⟩).val else 0
  apply inj_le m n g
  · intro i hi; simp [g, hi]
  · intro i j hi hj h
    have hh : (e ⟨i,hi⟩).val = (e ⟨j,hj⟩).val := by simpa [g,hi,hj] using h
    exact congrArg Fin.val (he (Fin.ext hh))

private def pack {n m : Nat} (a : Fin n) (b : Fin m) : Fin (n*m) :=
  ⟨n * b.val + a.val, by
    calc
      _ < n * b.val + n := Nat.add_lt_add_left a.isLt _
      _ = n * (b.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ _ := Nat.mul_le_mul_left _ b.isLt⟩

private theorem pack_injective {n m : Nat} {a c : Fin n} {b d : Fin m}
    (h : pack a b = pack c d) : a = c ∧ b = d := by
  have hm := congrArg (fun x : Fin (n*m) => x.val % n) h
  have hd := congrArg (fun x : Fin (n*m) => x.val / n) h
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  exact ⟨Fin.ext (by
    simpa only [pack, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt c.isLt] using hm),
    Fin.ext (by simpa only [pack, Nat.mul_add_div hn, Nat.div_eq_of_lt a.isLt,
      Nat.div_eq_of_lt c.isLt, Nat.add_zero] using hd)⟩

private def paired {X Y : Type} {s t : Nat}
    (a : X → Fin (16^s)) (b : Y → Fin (16^t)) (xy : X × Y) : Fin (16^(s+t)) :=
  (pack (a xy.1) (b xy.2)).cast (Nat.pow_add 16 s t).symm

private theorem paired_injective {X Y : Type} {s t : Nat}
    {a : X → Fin (16^s)} {b : Y → Fin (16^t)}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    Function.Injective (paired a b) := by
  intro x y h
  have hv : (pack (a x.1) (b x.2)).val = (pack (a y.1) (b y.2)).val :=
    congrArg (fun z : Fin (16^(s+t)) => z.val) h
  have hh := pack_injective (Fin.ext hv)
  exact Prod.ext (ha hh.1) (hb hh.2)

/-- Base-16 encoding of an ordered tuple of field elements. -/
def encodeDigits : (n : Nat) → (Fin n → Fin 16) → Fin (16^n)
  | 0, _ => 0
  | n+1, f => (pack (encodeDigits n (fun i => f i.succ)) (f 0)).cast (Nat.pow_succ 16 n).symm

theorem encodeDigits_injective (n : Nat) : Function.Injective (encodeDigits n) := by
  induction n with
  | zero =>
    intro a b _
    funext i
    exact i.elim0
  | succ n ih =>
    intro a b h
    have hv : (pack (encodeDigits n (fun i => a i.succ)) (a 0)).val =
        (pack (encodeDigits n (fun i => b i.succ)) (b 0)).val :=
      congrArg (fun z : Fin (16^(n+1)) => z.val) h
    obtain ⟨ht, hh⟩ := pack_injective (Fin.ext hv)
    funext i
    exact Fin.cases hh (fun j => congrFun (ih ht) j) i

/-- Cardinality version of rank loss. Over GF(16), a rank-r image has 16^r points.
    The input ranks can therefore be supplied by independent enumeration or a basis. -/
theorem rank_of_encoding
    {X Y Z : Type} {r s t : Nat}
    (points : Fin (16^r) → X) (hp : Function.Injective points)
    (e : X → Y × Z) (he : Function.Injective e)
    (left : Y → Fin (16^s)) (hl : Function.Injective left)
    (right : Z → Fin (16^t)) (hr : Function.Injective right) :
    r ≤ s + t := by
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 16)).mp
    (fin_card _ ((paired_injective hl hr).comp (he.comp hp)))

/-- Images are compared by their GF(16) cardinalities. The arrow between the
    one-sided images is supplied by equality of transpose ranks. -/
theorem projected_rank
    (B : XorMod V) (C : XorMod W) (J : XorMod Y)
    (u : V → W) (g : V → V) (ut : W → V) (pr : V → Y)
    (hu : ∀ a b, u (B.add a b) = C.add (u a) (u b))
    (hg : ∀ a b, g (B.add a b) = B.add (g a) (g b))
    (ht : ∀ a b, ut (C.add a b) = B.add (ut a) (ut b))
    (hp : ∀ a b, pr (B.add a b) = J.add (pr a) (pr b))
    (transpose : Image (u ∘ g) → Image (g ∘ ut))
    (htranspose : Function.Injective transpose)
    {r t j k : Nat}
    (points : Fin (16^r) → Image g) (hpoints : Function.Injective points)
    (target : Image (u ∘ (g ∘ ut)) → Fin (16^t)) (htarget : Function.Injective target)
    (projected : Image (pr ∘ g) → Fin (16^j)) (hprojected : Function.Injective projected)
    (active : {x : V // u x = C.zero ∧ pr x = J.zero} → Fin (16^k))
    (hactive : Function.Injective active) :
    r ≤ t + 2 * (j + k) := by
  obtain ⟨loss, hloss⟩ := loss_split B C J u g pr hu hp
  let code := paired projected active ∘ loss
  have hcode : Function.Injective code := (paired_injective hprojected hactive).comp hloss
  obtain ⟨split₁, hs₁⟩ := image_split B B C u g hu hg
  obtain ⟨split₂, hs₂⟩ := image_split C B C u (g ∘ ut) hu (by
    intro a b; exact (congrArg g (ht a b)).trans (hg _ _))
  let lift : Loss C u (g ∘ ut) → Loss C u g := fun x =>
    ⟨x.val, x.property.1, by obtain ⟨a, ha⟩ := x.property.2; exact ⟨ut a, ha⟩⟩
  have hlift : Function.Injective lift := by
    intro a b h; exact Subtype.ext (congrArg (fun x : Loss C u g => x.val) h)
  -- Combine the second projection loss with the exact target, then the first loss.
  let mid (x : Image (u ∘ g)) := split₂ (transpose x)
  have hmid : Function.Injective mid := hs₂.comp htranspose
  let all (x : Image g) :=
    ((mid (split₁ x).1).1, ((mid (split₁ x).1).2, (split₁ x).2))
  have hall : Function.Injective all := by
    intro a b h
    have h₁ := congrArg (fun x => x.1) h
    have h₂ := congrArg (fun x => x.2.1) h
    have h₃ := congrArg (fun x => x.2.2) h
    exact hs₁ (Prod.ext (hmid (Prod.ext h₁ h₂)) h₃)
  have h := rank_of_encoding points hpoints all hall target htarget
    (paired (code ∘ lift) code) (paired_injective (hcode.comp hlift) hcode)
  omega

end Matmul4x4.Proofs.ProjectedRank
