import Matmul4x4.Proofs.TaggedAdjacency
import Matmul4x4.Proofs.ConnectedLeafBudget
import Matmul4x4.Proofs.InversePairingCharacter
import Matmul4x4.Proofs.LocalBranch

namespace Matmul4x4.Proofs.SharedLeafEquality

open Pigeonhole CharacterRows InversePairingCharacter

namespace Component

variable {V : Type} [DecidableEq V]
open ConnectedLeafBudget

omit [DecidableEq V] in
private theorem balance (vs : List V) (d : V → Nat) (used : ∀ v ∈ vs, 0 < d v) :
    (vs.filter (fun v => d v == 1)).length + sumList d vs =
    2 * vs.length + sumList (fun v => d v - 2) vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have ht := ih (fun w hw => used w (.tail _ hw))
    have hv := used v (.head _)
    by_cases h : d v = 1 <;> simp [h] <;> omega

private theorem count_sum (vs : List V) (v : V) :
    sumList (fun w => if w = v then 1 else 0) vs = vs.count v := by
  induction vs with
  | nil => rfl
  | cons w ws ih => by_cases h : w = v <;> simp [h, ih, Nat.add_comm]

private theorem degree_sum (vs : List V) (es : List (V × V)) (nd : vs.Nodup)
    (ends : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs) :
    sumList (degree es) vs = 2 * es.length := by
  induction es with
  | nil =>
    change sumList (fun _ => 0) vs = _
    simp [sumList_const]
  | cons e es ih =>
    have eq : degree (e::es) = fun v =>
        ((if v=e.1 then 1 else 0) + (if v=e.2 then 1 else 0)) + degree es v := rfl
    obtain ⟨h1,h2⟩ := ends e (.head _)
    rw [eq, sumList_add, sumList_add, count_sum, count_sum,
      List.nodup_iff_count_of_mem.mp nd _ h1, List.nodup_iff_count_of_mem.mp nd _ h2,
      ih (fun f hf => ends f (.tail _ hf))]
    simp
    omega

/-- Raw multiplicity appears in the equality. Saturation of the connected
leaf bound forces exactly the minimum number of edges, even after parity. -/
theorem equality (vs : List V) (es : List (V × V)) (nd : vs.Nodup)
    (ends : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs)
    (used : ∀ v ∈ vs, 0 < degree es v)
    (missed : List V) (nmiss : missed.Nodup)
    (leaf : ∀ v ∈ missed, v ∈ vs ∧ degree es v = 1)
    (sat : missed.length = 2 + sumList (fun v => degree es v - 2) vs)
    (conn : Connected vs es) :
    es.length + 1 = vs.length ∧ ∀ v ∈ vs, degree es v = 1 → v ∈ missed := by
  let ls := vs.filter fun v => degree es v == 1
  have sub : missed ⊆ ls := fun v hv =>
    List.mem_filter.mpr ⟨(leaf v hv).1, beq_iff_eq.mpr (leaf v hv).2⟩
  have h₁ := nmiss.length_le_of_subset sub
  have h₂ := edge_floor vs es nd conn
  have h₃ := balance vs (degree es) used
  rw [degree_sum vs es nd ends] at h₃
  change ls.length + 2 * es.length = _ at h₃
  refine ⟨by omega, ?_⟩
  intro v hv d
  have mem : v ∈ ls := List.mem_filter.mpr ⟨hv, beq_iff_eq.mpr d⟩
  apply Classical.byContradiction
  intro hn
  have ext : v::missed ⊆ ls := fun w hw =>
    (List.mem_cons.mp hw).elim (fun e => e ▸ mem) (fun h => sub h)
  have cap := (List.nodup_cons.mpr ⟨hn,nmiss⟩).length_le_of_subset ext
  simp only [List.length_cons] at cap
  omega

/-- A repeated raw edge leaves every cut connected after removing one copy.
It consumes an extra slot even if the two copies cancel in parity. -/
theorem parallel_excess (vs : List V) (pre post : List (V × V)) (e : V × V)
    (nd : vs.Nodup) (conn : Connected vs (pre ++ e::post))
    (other : e ∈ pre++post ∨ (e.2,e.1) ∈ pre++post) :
    vs.length ≤ (pre ++ e::post).length := by
  have short : Connected vs (pre++post) := by
    intro us hleft hright
    obtain ⟨f,hf,cut⟩ := conn us hleft hright
    rcases List.mem_append.mp hf with hl | hr
    · exact ⟨f,List.mem_append_left _ hl,cut⟩
    · rcases List.mem_cons.mp hr with eq | hr
      · subst f
        rcases other with h | h
        · exact ⟨e,h,cut⟩
        · exact ⟨(e.2,e.1),h,cut.symm⟩
      · exact ⟨f,List.mem_append_right _ hr,cut⟩
  have floor := edge_floor vs (pre++post) nd short
  simpa [Nat.add_assoc] using floor

end Component

/-- Equality in a sum of upper bounds forces every summand to attain its
individual upper bound. Applied to the singular component partition, this
recovers both the exact component kernel count and local leaf saturation. -/
theorem sum_saturation {α : Type} (xs : List α) (actual cap : α → Nat)
    (le : ∀ x ∈ xs, actual x ≤ cap x)
    (eq : sumList actual xs = sumList cap xs) :
    ∀ x ∈ xs, actual x = cap x := by
  induction xs with
  | nil => simp
  | cons h ts ih =>
    have head := le h (.head _)
    have tail (x) (hx : x ∈ ts) := le x (.tail _ hx)
    have bounds := sumList_le actual cap ts tail
    simp only [sumList_cons] at eq
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih tail (by omega) x hx

/-- A list of singular components accounts for at most two misses per
unit of nullity plus its branch excess. At equality all nullities are one,
there is no branch excess outside the list, and each component saturates. -/
theorem component_partition_saturation {α : Type}
    (parts : List α) (nul branch miss : α → Nat) (totalBranch : Nat)
    (singular : ∀ p ∈ parts, 1 ≤ nul p)
    (localCap : ∀ p ∈ parts, miss p ≤ 2 + branch p)
    (branchCap : sumList branch parts ≤ totalBranch)
    (tight : sumList miss parts = 2 * sumList nul parts + totalBranch) :
    sumList branch parts = totalBranch ∧
    ∀ p ∈ parts, nul p = 1 ∧ miss p = 2 + branch p := by
  have branchBound := sumList_le miss (fun p => 2 + branch p) parts localCap
  rw [sumList_add, sumList_const] at branchBound
  have nullBound := sumList_le (fun _ => 1) nul parts singular
  rw [sumList_const, Nat.one_mul] at nullBound
  have n : sumList nul parts = parts.length := by omega
  refine ⟨by omega, ?_⟩
  have sumNull : sumList (fun _ => 1) parts = sumList nul parts := by
    rw [sumList_const, Nat.one_mul, n]
  have sumMiss : sumList miss parts = sumList (fun p => 2 + branch p) parts := by
    rw [sumList_add, sumList_const]
    omega
  intro p hp
  exact ⟨(sum_saturation parts _ _ singular sumNull p hp).symm,
    sum_saturation parts _ _ localCap sumMiss p hp⟩

/-- On the four standard evaluation coordinates, the branching selectors
through any given slot separate its tag from every other linear tag. -/
theorem four_selectors_identify :
    ∀ (i : Fin 4) (t : F),
    let basis : List F := [1,2,4,8]
    let e := basis.get (Fin.cast (by decide : 4 = basis.length) i)
    let through := (finList 16).filter fun f =>
      charBit f e && decide (3 ≤ (basis.filter (charBit f)).length)
    through.length = 4 ∧ (through.all (fun f => charBit f t)=true → t=e) := by decide

/-- Complete arithmetic closure once the component counts and the final
zero-surplus endpoint obstruction have been extracted from the slots. -/
theorem impossible_counts (B Z L E J C U I : Nat)
    (degree : L+Z=8+B) (frequent : 4≤B)
    (visibility : J+2*E+8*Z≤6)
    (branch : 2*J+4*E+C+16*Z≤24)
    (missing : U≤2*J+C)
    (isolated : I≤L ∧ 4*I≤6*E)
    (triple : 4*L≤4*I+6*E+2*U)
    (one : E=1 → I=0)
    (two : E=2 → U≤10)
    (full : J=0 → U=0)
    (rank32 : E=0 → 2*L≤U)
    (equality : E=0 → B=4 → Z=0 → U=2*J+C → False) : False := by
  have split : E=0 ∨ E=1 ∨ E=2 ∨ E=3 := by omega
  rcases split with h | h | h | h
  · have hl := rank32 h
    exact equality h (by omega) (by omega) (by omega)
  · have hi := one h
    omega
  · have hu := two h
    omega
  · have hu := full (by omega)
    omega

/-- Two basis hubs contribute at most six branch units to at most two
singular selectors. The one-selector case requires no basis hypothesis. -/
theorem two_surplus_capacity (J singular hubA hubB other U : Nat)
    (j : J≤2) (s : singular≤J)
    (smallA : hubA≤2*singular) (smallB : hubB≤2*singular)
    (basisA : J=2 → hubA≤singular+1)
    (basisB : J=2 → hubB≤singular+1)
    (noOther : 0<J → other=0)
    (empty : J=0 → U=0)
    (budget : U≤2*J+hubA+hubB+other) : U≤10 := by
  by_cases zero : J=0
  · simp [empty zero]
  · have ho := noOther (by omega)
    by_cases two : J=2
    · have a := basisA two
      have b := basisB two
      omega
    · omega


/-- No basis hub contributes more than three selected branch units to two
distinct singular selectors. This is the bound used in the two-surplus case. -/
theorem basis_hub_two_selectors (tags singular : List F)
    (four : tags.length=4) (nd : singular.Nodup) (cnt : singular.length≤2)
    (basis : ∀ f : F, 0<f.val → tags.any (charBit f)=true) :
    sumList (fun f => (tags.filter (charBit f)).length - 2) singular ≤ 3 := by
  have h := LocalBranch.four_sum tags singular four nd basis
  omega

section Image

open Algebra CharacterIntersection SharedImageLeaf TaggedAdjacency InverseLeaf

private theorem fin_nodup (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [finList, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨j, _, hj⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero j hj
    · exact List.pairwise_map.mpr (ih.imp (fun h he => h (Fin.succ_inj.mp he)))

private theorem eval_unit {n : Nat} (i : Fin n) (v : Cube n) :
    parity (finList n) (fun j => (i==j) && v j) = v i := by
  have aux (xs : List (Fin n)) (nd : xs.Nodup) :
      parity xs (fun j => (i==j) && v j) = (decide (i∈xs) && v i) := by
    induction xs with
    | nil => rfl
    | cons j js ih =>
      rw [parity_cons, ih (List.nodup_cons.mp nd).2]
      by_cases eq : i=j
      · subst j
        simp [(List.nodup_cons.mp nd).1,bxor_false]
      · simp [Bool.beq_eq_decide_eq,eq,false_bxor]
  simpa only [mem_finList,decide_true,Bool.true_and] using aux (finList n) (fin_nodup n)

/-- A rank-32 adjacency enforces its intrinsic leaf pairing throughout its
image, regardless of how many active directions the raw graph has. -/
theorem leaf_of_rank32_image {n : Nat} (A : Matrix n n) (X : Matrix 32 n)
    (f : F) (hf : 0 < f.val) (i j : Fin n)
    (factor : mul X (mul A (transpose X)) = omegaMat4 (f16Mat f))
    (code : Cube n → Cube 32)
    (inject : ∀ u v, code (act A u) = code (act A v) → act A u = act A v)
    (row : ∀ k, A i k = (j==k))
    (image : ∃ w, act A w = unit i) :
    pairing (fun k => X k j) (applyForm (invForm f) (fun k => X k i)) = true := by
  have right (v : Cube 32) :
      act X (act A (act (transpose X) (applyForm (invForm f) v))) = v := by
    rw [act_mul A (transpose X), act_mul X, factor]
    change applyForm (omegaMat4 (f16Mat f)) (applyForm (invForm f) v) = v
    rw [←form_eq]
    exact apply_inverse f hf v
  obtain ⟨w,hw⟩ := image
  have identity := image_identity (act A) (act X) (act (transpose X))
    (applyForm (invForm f)) code inject right w
  rw [hw] at identity
  have col : act X (unit i) = fun k => X k i := by
    funext k
    change parity (finList n) (fun z => X k z && (i==z)) = X k i
    simpa only [Bool.and_comm] using eval_unit i (X k)
  rw [col] at identity
  let z := act (transpose X) (applyForm (invForm f) (fun k => X k i))
  have eval : act A z i = z j := by
    unfold act
    simpa only [row] using eval_unit j z
  have bit := congrFun identity i
  change act A z i = unit i i at bit
  rw [eval] at bit
  simpa [z,act,transpose,pairing,unit] using bit

/-- Exact-slot specialization of the image constraint. A missing-coordinate
certificate is necessary for every active failed physical leaf. -/
theorem tagged_failed_leaf_missing [DecidableEq LinVec]
    (ks : List LinVec) (pre : List Row) (r : Row) (post : List Row)
    (f : F) (hf : 0<f.val) (x y : LinVec) (hx : x ∈ ks) (hy : y ∈ ks)
    (ne : x ≠ y) (lit : charBit f r.tag = true)
    (ends : (r.u=x ∧ r.v=y) ∨ (r.u=y ∧ r.v=x))
    (alone : ∀ s ∈ pre++post, s.u≠x ∧ s.v≠x)
    (target : selected f (pre ++ r::post) = omegaMat4 (f16Mat f))
    (cover : ∀ s ∈ pre ++ r::post, s.u∈ks ∧ s.v∈ks)
    (code : Cube ks.length → Cube 32)
    (inject : let A := adjacency ks f (pre ++ r::post)
      ∀ u v, code (act A u)=code (act A v) → act A u=act A v)
    (fail : failed r.tag (functional x y) f = true) :
    ¬ ∃ w, act (adjacency ks f (pre ++ r::post)) w = unit (index ks x hx) := by
  intro image
  have factor := factorization (pre ++ r::post) f ks (fun s hs _ => cover s hs)
  rw [target] at factor
  have test := leaf_of_rank32_image _ (directions ks) f hf _ _ factor code inject
    (physical_leaf_row ks f pre r post x y hx hy ne lit ends (fun s hs _ => alone s hs)) image
  have cx := direction_index ks x hx
  have cy := direction_index ks y hy
  rw [cx,cy,pairing_as_character] at test
  simp [failed,lit,test] at fail

end Image

end Matmul4x4.Proofs.SharedLeafEquality
