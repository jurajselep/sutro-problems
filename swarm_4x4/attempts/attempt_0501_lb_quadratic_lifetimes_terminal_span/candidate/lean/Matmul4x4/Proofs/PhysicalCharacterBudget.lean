import Matmul4x4.Proofs.TaggedAdjacency
import Matmul4x4.Proofs.MatrixLeafBudget

namespace Matmul4x4.Proofs.PhysicalCharacterBudget
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection InverseLeaf SharedImageLeaf
open TaggedAdjacency ConnectedLeafBudget

private theorem budget_at_length {n : Nat} (len : n=33) (f : Fin 16) (hf : 0<f.val)
    (M : Matrix n n) (X : Matrix 32 n) (hs : ∀ i j, M i j=M j i) (diag : ∀ i, M i i=false)
    (factorization : mul X (mul M (transpose X))=omegaMat4 (f16Mat f)) (es : List (Fin n × Fin n))
    (hedge : ∀ i j, M i j=true → (i,j) ∈ es ∨ (j,i) ∈ es) (failed : List (Fin n))
    (nd : failed.Nodup) (leaf : ∀ i ∈ failed, degree es i=1 ∧ ∃ j, (∀ k, M i k=(j==k)) ∧
      pairing (fun k => X k j) (applyForm (invForm f) (fun k => X k i))=false)
    (d : Fin n → Nat) (hd : ∀ v, degree es v ≤ d v) :
    failed.length ≤ 2 + sumList (fun v => d v-2) (finList n) := by
  subst n
  exact MatrixLeafBudget.character_budget f hf M X hs diag factorization es hedge failed nd leaf d hd

variable [DecidableEq LinVec]

/-- Count both endpoint occurrences of each selected raw product, before parity cancellation. -/
def selectedDegree (ks : List LinVec) (f : Fin 16) (rs : List Row) (i : Fin ks.length) :=
  sumList (fun r => if charBit f r.tag then
    b2n (position ks r.u i) + b2n (position ks r.v i) else 0) rs

theorem raw_degree_exact (ks : List LinVec) (f : Fin 16) (rs : List Row) (i : Fin ks.length)
    (cover : ∀ r∈rs, charBit f r.tag=true → r.u∈ks ∧ r.v∈ks) :
    degree (rawEdges ks f rs) i = selectedDegree ks f rs i := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun s hs => cover s (List.Mem.tail _ hs))
    cases h : charBit f r.tag with
    | false => simpa [rawEdges,rawEdge,selectedDegree,sumList,h] using tail
    | true =>
      obtain ⟨hu,hv⟩ := cover r (List.Mem.head _) h
      simp only [rawEdges, List.filterMap_cons, rawEdge, h, hu, hv, and_self,
        dite_true, degree, sumList, selectedDegree, ite_true] at tail ⊢
      change ((if i=index ks r.u hu then 1 else 0) + (if i=index ks r.v hv then 1 else 0)) + _ =
        (b2n (index ks r.u hu==i) + b2n (index ks r.v hv==i)) + _
      rw [tail]
      have eq_charge (a : Fin ks.length) : (if i=a then 1 else 0) = b2n (a==i) := by
        by_cases h : i=a
        · subst a
          simp [b2n]
        · simp [b2n,h,Ne.symm h]
      simp only [eq_charge]

theorem leaf_degree_one (ks : List LinVec) (f : Fin 16) (pre : List Row) (r : Row)
    (post : List Row) (x y : LinVec) (hx : x∈ks) (hne : x≠y) (lit : charBit f r.tag=true)
    (orientation : (r.u=x ∧ r.v=y) ∨ (r.u=y ∧ r.v=x))
    (alone : ∀ s∈pre++post, charBit f s.tag=true → s.u≠x ∧ s.v≠x) :
    selectedDegree ks f (pre++r::post) (index ks x hx) = 1 := by
  let wt := fun s : Row => if charBit f s.tag then
    b2n (position ks s.u (index ks x hx)) + b2n (position ks s.v (index ks x hx)) else 0
  have off (s) (hs : s∈pre++post) : wt s=0 := by
    cases h : charBit f s.tag with
    | false => simp [wt,h]
    | true =>
      obtain ⟨hu,hv⟩ := alone s hs h
      simp [wt,h,position_index,hu,hv,b2n]
  have clear (xs : List Row) (sub : xs ⊆ pre++post) : sumList wt xs=0 := by
    have b := sumList_le wt (fun _ => 0) xs (fun s hs => by simp [off s (sub hs)])
    simpa [sumList_const] using b
  have hit : wt r=1 := by
    rcases orientation with ⟨hu,hv⟩ | ⟨hu,hv⟩ <;>
      simp [wt,lit,hu,hv,position_index,Ne.symm hne,b2n]
  change sumList wt (pre++r::post) = 1
  simp [sumList_append, sumList, clear pre (fun _ hm => List.mem_append_left _ hm),
    clear post (fun _ hm => List.mem_append_right _ hm),hit]

/-- Exactly one selected product occurs at this physical endpoint and its actual inverse
pairing with its partner evaluates to zero. -/
def MissedLeaf (ks : List LinVec) (f : Fin 16) (rs : List Row) (i : Fin ks.length) : Prop :=
  ∃ (pre : List Row) (r : Row) (post : List Row) (x y : LinVec) (hx : x∈ks),
    rs=pre++r::post ∧ i=index ks x hx ∧ x≠y ∧ charBit f r.tag=true ∧
      ((r.u=x ∧ r.v=y) ∨ (r.u=y ∧ r.v=x)) ∧
      (∀ s∈pre++post, charBit f s.tag=true → s.u≠x ∧ s.v≠x) ∧
      pairing y (applyForm (invForm f) x)=false

/-- For 33 active operands, failed physical leaves can consume at most the two ends
of one component plus the total branch excess of the selected raw product occurrences. -/
theorem physical_budget (ks : List LinVec) (len : ks.length=33) (f : Fin 16) (hf : 0<f.val)
    (rs : List Row) (he : selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r∈rs, charBit f r.tag=true → r.u∈ks ∧ r.v∈ks)
    (failed : List (Fin ks.length)) (nd : failed.Nodup) (miss : ∀ i∈failed, MissedLeaf ks f rs i) :
    failed.length ≤ 2 + sumList (fun i => selectedDegree ks f rs i-2) (finList ks.length) := by
  apply budget_at_length len f hf (adjacency ks f rs) (directions ks) (symmetric ks f rs)
    (diagonal_zero ks f rs) ((factorization rs f ks cover).trans he) (rawEdges ks f rs)
    (raw_edge_support ks f rs cover) failed nd _ _ (fun i => Nat.le_of_eq (raw_degree_exact ks f rs i cover))
  intro i hi
  obtain ⟨pre,r,post,x,y,hx,rfl,rfl,hne,lit,ori,alone,hm⟩ := miss i hi
  have hmem : r∈pre++r::post := List.mem_append_right _ (List.Mem.head _)
  obtain ⟨hu,hv⟩ := cover r hmem lit
  have hy : y∈ks := by rcases ori with ⟨_,e⟩ | ⟨e,_⟩; exact e ▸ hv; exact e ▸ hu
  refine ⟨(raw_degree_exact _ _ _ _ cover).trans (leaf_degree_one _ _ _ _ _ _ _ hx hne lit ori alone),
    index ks y hy,physical_leaf_row _ _ _ _ _ _ _ hx hy hne lit ori alone,?_⟩
  rw [direction_index,direction_index,hm]

/-- The near-character budget at the actual locked program entry point. The product tagging
is independent of the character; the graph, null vector, and directions are derived internally. -/
theorem program_near_budget (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row, rs.map (fun r => (r.u,r.v)) =
        FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ∀ (ks : List LinVec), (∀ r∈rs, r.u∈ks ∧ r.v∈ks) → ∀ f : Fin 16, 0<f.val →
        let as := active rs f ks
        as.length=33 → ∀ failed : List (Fin as.length), failed.Nodup →
        (∀ i∈failed, MissedLeaf as f rs i) →
        failed.length ≤ 2 + sumList (fun i => selectedDegree as f rs i-2) (finList as.length) := by
  obtain ⟨_,_,_,m,c,hr,hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hp,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p hr hc)
  exact ⟨rs,hp,fun ks hk f hf len fs nd hfs =>
    physical_budget _ len f hf rs (he f) (active_cover rs f ks hk) fs nd hfs⟩

end Matmul4x4.Proofs.PhysicalCharacterBudget
