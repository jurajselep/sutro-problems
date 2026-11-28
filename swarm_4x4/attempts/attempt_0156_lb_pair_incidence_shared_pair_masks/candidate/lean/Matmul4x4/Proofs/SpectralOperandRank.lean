import Matmul4x4.Proofs.WeightedOperandGraph

namespace Matmul4x4.Proofs.SpectralOperandRank

open Algebra Pigeonhole ParitySupport ProjectedRank WeightedOperandGraph

/-- The spectral projector polynomial `C³ + α C² + α² C + (α³+1) I`. -/
def spectral (i j : Fin 4) : F16 :=
  gate (idMat4 i j) 9#4 ^^^ gate (compP1 i j) 4#4 ^^^
    gate (compP2 i j) 2#4 ^^^ gate (compP3 i j) 1#4

private def block (a : Fin 32) : Fin 8 :=
  ⟨if a.val < 16 then a.val % 4 else 4 + (a.val - 16) / 4, by
    split <;> omega⟩

private def scale (a : Fin 32) : F16 :=
  if a.val < 16 then #[9#4, 4#4, 2#4, 1#4][a.val / 4]!
  else #[1#4, 2#4, 4#4, 8#4][a.val % 4]!

private def sample (k : Fin 8) : Fin 32 :=
  ⟨if k.val < 4 then 12 + k.val else 16 + 4 * (k.val - 4), by
    split <;> omega⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem target_rows_checked :
    (finList 32).all (fun a => (finList 32).all (fun b =>
      target spectral a b == mul (scale a) (target spectral (sample (block a)) b))) = true := by
  decide

private theorem target_rows (a b : Fin 32) :
    target spectral a b = mul (scale a) (target spectral (sample (block a)) b) :=
  eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _ target_rows_checked a) b)

/-- The eight selected rows determine the whole image of the exact target. -/
def targetCode (v : Image (act (finList 32) (target spectral))) : Fin (16^8) :=
  encodeDigits 8 (fun k => (v.val (sample k)).toFin)

theorem targetCode_injective : Function.Injective targetCode := by
  intro a b h
  have hs := encodeDigits_injective 8 h
  obtain ⟨x, hx⟩ := a.property
  obtain ⟨y, hy⟩ := b.property
  have hsample (k : Fin 8) : a.val (sample k) = b.val (sample k) :=
    BitVec.eq_of_toFin_eq (congrFun hs k)
  apply Subtype.ext
  funext i
  have recover (z : Fin 32 → F16) :
      act (finList 32) (target spectral) z i =
      mul (scale i) (act (finList 32) (target spectral) z (sample (block i))) := by
    unfold act
    rw [← sum_mul]
    exact sum_congr _ (fun j _ => by rw [target_rows i j, mul_assoc])
  rw [← hx, ← hy, recover, recover, hx, hy, hsample]

/-- Rank transfer for the genuine exact tensor with the GF(16) spectral coefficients.
    The one-sided transpose and basis cardinalities are explicit certificate inputs. -/
theorem exact_projected_rank [DecidableEq V] (vs : List V) (hn : vs.Nodup) (hm : ∀ v, v ∈ vs)
    (U : V → LinVec) (es : List (Edge V))
    (h : ∀ i j, expand (fun t => t i j) (es.map (Edge.tagged U)) = cOut i j)
    (I : Type) (inactive : I → V) {r j k : Nat}
    (certificates : let u := act vs (operand U)
     let g := act vs (adjacency (tagWeight spectral) es)
     let ut := act (finList 32) (transpose (operand U))
     let pr := fun (x : V → F16) i => x (inactive i)
     ∃ transposeCode : Image (u ∘ g) → Image (g ∘ ut),
     ∃ points : Fin (16^r) → Image g,
     ∃ projected : Image (pr ∘ g) → Fin (16^j),
     ∃ active : {x : V → F16 // u x = (vectorXor _).zero ∧ pr x = (vectorXor _).zero} →
         Fin (16^k),
     Function.Injective transposeCode ∧ Function.Injective points ∧
       Function.Injective projected ∧ Function.Injective active) :
    r ≤ 8 + 2 * (j+k) := by
  obtain ⟨tr, points, proj, active, htr, hpoints, hproj, hactive⟩ := certificates
  have he := congrArg (act (finList 32)) (exact_congruence vs hn hm U es spectral h)
  rw [act_compose, act_compose] at he
  refine projected_rank (vectorXor V) (vectorXor (Fin 32)) (vectorXor I)
    _ _ _ _ (act_add _ _) (act_add _ _) (act_add _ _) (fun _ _ => rfl)
    tr htr points hpoints ?_ ?_ proj hproj active hactive
  · exact fun x => targetCode ⟨x.val, he ▸ x.property⟩
  · intro a b hab
    exact Subtype.ext (congrArg (fun x => x.val) (targetCode_injective hab))

/-- At the surviving count `(P,D)=(36,50)`, writing `L` for the inactive
    projection defect forces at least `6 + 2L` units of weighted graph defect. -/
theorem defect_at_fifty (rank defect j k L inactiveCount : Nat)
    (hgraph : rank + defect = 50) (hsize : j + L = inactiveCount)
    (hactive : inactiveCount + k = 18) (htransfer : rank ≤ 8 + 2 * (j + k)) :
    6 + 2 * L ≤ defect := by omega

end Matmul4x4.Proofs.SpectralOperandRank
