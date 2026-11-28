import Matmul4x4.Proofs.TaggedAdjacency
import Matmul4x4.Proofs.InversePairingCharacter

namespace Matmul4x4.Proofs.StarSyndrome
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection InverseLeaf InversePairingCharacter
open SharedImageLeaf TaggedAdjacency

theorem square_section (S : Cube 32 → Cube 32) (read : Cube 32 → Cube 32)
    (right : ∀ v, read (S v)=v) (x : Cube 32) : S (read x)=x :=
  image_identity id read S id id (fun _ _ h => h) right x

/-- For a saturated matrix pencil, the physical operand column-index projection is exactly
the identity. This covers every operand simultaneously. -/
theorem saturated_section {n : Nat} (hn : n=32) (f : F) (hf : 0<f.val)
    (M : Matrix n n) (X : Matrix 32 n) (fac : mul X (mul M (transpose X))=omegaMat4 (f16Mat f))
    (v : Cube n) : act M (act (transpose X) (applyForm (invForm f) (act X v)))=v := by
  subst n
  apply square_section (fun v => act M (act (transpose X) (applyForm (invForm f) v))) (act X)
  intro u
  rw [act_mul M (transpose X),act_mul X,fac]
  change applyForm (omegaMat4 (f16Mat f)) (applyForm (invForm f) u) = u
  rw [← form_eq]
  exact apply_inverse f hf u

private theorem invsymm : ∀ (f : F) (i j : Fin 32), invForm f i j = invForm f j i := by decide
theorem swap (f : F) (u v : LinVec) :
    pairing v (applyForm (invForm f) u) = pairing u (applyForm (invForm f) v) := by
  change dot v (act (invForm f) u) = dot u (act (invForm f) v)
  rw [dot_act]
  have eq : transpose (invForm f)=invForm f := funext fun i => funext fun j => invsymm f j i
  rw [eq]
  apply parity_congr
  intro i _
  exact Bool.and_comm _ _

variable [DecidableEq LinVec]
private theorem apply_edge (ks : List LinVec) (u v : LinVec) (hu : u∈ks) (hv : v∈ks)
    (z : LinVec) (i : Fin ks.length) :
    act (edge ks u v) (act (transpose (directions ks)) z) i =
      bxor (position ks u i && pairing v z) (position ks v i && pairing u z) := by
  let y := act (transpose (directions ks)) z
  have endpoint (a : LinVec) (ha : a∈ks) : dot (position ks a) y = pairing a z := by
    change dot (position ks a) (act (transpose (directions ks)) z) = _
    rw [dot_act]
    change dot (act (directions ks) (position ks a)) z = _
    rw [recover_direction ks a ha]
    rfl
  rw [← endpoint u hu,← endpoint v hv]
  change parity (finList ks.length) (fun j => bxor
      (position ks u i && position ks v j) (position ks v i && position ks u j) && y j) = _
  simp only [bxor_and_distrib_right,parity_xor]
  congr 1 <;> unfold dot <;> rw [Bool.and_comm,← parity_and] <;>
    apply parity_congr <;> intro j _ <;> simp only [Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]

private theorem star_action (ks : List LinVec) (rs : List Row) (f : F) (z : LinVec)
    (cover : ∀ r∈rs, charBit f r.tag=true → r.u∈ks ∧ r.v∈ks) (i : Fin ks.length) :
    act (adjacency ks f rs) (act (transpose (directions ks)) z) i =
      parity rs (fun r => charBit f r.tag && bxor
        (position ks r.u i && pairing r.v z) (position ks r.v i && pairing r.u z)) := by
  induction rs with
  | nil => simp [act,adjacency]
  | cons r rs ih =>
    have tail := ih (fun s hs => cover s (.tail _ hs))
    cases hr : charBit f r.tag with
    | false => simpa [adjacency,hr,false_bxor] using tail
    | true =>
      obtain ⟨hu,hv⟩ := cover r (.head _) hr
      simp only [adjacency,hr,ite_true,parity_cons,Bool.true_and]
      rw [← apply_edge ks _ _ hu hv z i,← tail]
      change parity _ (fun j => bxor _ _ && _) = _
      simp only [bxor_and_distrib_right,parity_xor,act]

/-- The single product contributes its same four-bit lambda at both physical endpoints;
a loop has two endpoint incidences and cancels. -/
def starBit (r : Row) (x : LinVec) (f : F) : Bool :=
  charBit f r.tag && (bxor (decide (r.u=x)) (decide (r.v=x)) &&
    charBit (functional r.u r.v) (inverseCode f))

theorem star_eq (ks : List LinVec) (rs : List Row) (f : F)
    (cover : ∀ r∈rs, charBit f r.tag=true → r.u∈ks ∧ r.v∈ks)
    (x : LinVec) (hx : x∈ks) :
    parity rs (fun r => starBit r x f) =
      act (adjacency ks f rs) (act (transpose (directions ks)) (applyForm (invForm f) x))
        (index ks x hx) := by
  rw [star_action ks rs f _ cover]
  apply parity_congr
  intro r _
  simp only [starBit,position_index,← pairing_as_character]
  by_cases hu : r.u=x <;> by_cases hv : r.v=x <;>
    simp [hu,hv,false_bxor,bxor_false,bxor_self,swap f x r.u]

/-- A saturated character forces odd parity of the successful incident products at
EVERY visible vertex, including operands of degree greater than one. -/
theorem saturated_star (ks : List LinVec) (len : ks.length=32) (rs : List Row)
    (f : F) (hf : 0<f.val) (he : selected f rs=omegaMat4 (f16Mat f))
    (cover : ∀ r∈rs, charBit f r.tag=true → r.u∈ks ∧ r.v∈ks) (x : LinVec) (hx : x∈ks) :
    parity rs (fun r => starBit r x f) = true := by
  have h := saturated_section len f hf (adjacency ks f rs) (directions ks)
    ((factorization rs f ks cover).trans he) (position ks x)
  rw [recover_direction ks x hx] at h
  rw [star_eq ks rs f cover x hx,congrFun h,position_index]
  simp

theorem program_star (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row, rs.map (fun r => (r.u,r.v)) =
      FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ∀ (ks : List LinVec), (∀ r∈rs, r.u∈ks ∧ r.v∈ks) → ∀ (f : F), 0<f.val →
        (active rs f ks).length=32 → ∀ x ∈ active rs f ks, parity rs (fun r => starBit r x f)=true := by
  obtain ⟨_,_,_,_,_,hr,hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hp,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p hr hc)
  exact ⟨rs,hp,fun ks hk f hf hn => saturated_star _ hn rs f hf (he f) (active_cover rs f ks hk)⟩
end Matmul4x4.Proofs.StarSyndrome
