import Matmul4x4.Proofs.InverseLeaf
import Matmul4x4.Proofs.LeafCharacterInverses

namespace Matmul4x4.Proofs.SharedImageLeaf
open Pigeonhole Algebra CharacterIntersection InverseLeaf

abbrev Cube (n : Nat) := Fin n → Bool
abbrev Matrix (rows cols : Nat) := Fin rows → Fin cols → Bool

private def cubes : (n : Nat) → List (Cube n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => (cubes n).flatMap (fun v => [Fin.cases false v, Fin.cases true v])

private theorem cubes_complete (n : Nat) (v : Cube n) : v ∈ cubes n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext (fun i => Fin.elim0 i))
  | succ n ih =>
    let tail := fun i : Fin n => v i.succ
    have split : Fin.cases (v 0) tail = v := by
      funext i
      exact Fin.cases rfl (fun j => rfl) i
    apply List.mem_flatMap.mpr
    refine ⟨tail,ih tail,?_⟩
    rw [← split]
    cases v 0 <;> simp

private def uniq {α : Type} [DecidableEq α] : List α → List α
 | [] => []
 | x::xs => if x∈xs then uniq xs else x::uniq xs

private theorem uniq_mem {α : Type} [DecidableEq α] (xs : List α) (x : α) : x ∈ uniq xs ↔ x∈xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : a∈xs
    · rw [uniq,if_pos ha,ih,List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl|h)
        · exact ha
        · exact h
    · simp only [uniq,if_neg ha,List.mem_cons,ih]

private theorem uniq_nodup {α : Type} [DecidableEq α] (xs : List α) : (uniq xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    by_cases hx : x∈xs
    · simpa only [uniq,if_pos hx] using ih
    · simpa only [uniq,if_neg hx,List.nodup_cons,uniq_mem] using And.intro hx ih

private theorem cube_onto (n : Nat) (g : Cube n → Cube n) (hg : ∀ x y, g x=g y → x=y)
    (w : Cube n) : ∃ v, g v=w := by
  classical
  let all := uniq (cubes n)
  have complete (v : Cube n) : v∈all := (uniq_mem _ _).mpr (cubes_complete n v)
  have nd : all.Nodup := uniq_nodup _
  apply Classical.byContradiction
  intro h
  have hn : w ∉ all.map g := by
    intro hm
    obtain ⟨v,_,hv⟩ := List.mem_map.mp hm
    exact h ⟨v,hv⟩
  have nm : (all.map g).Nodup := List.pairwise_map.mpr (nd.imp (fun hxy he => hxy (hg _ _ he)))
  have more := (List.nodup_cons.mpr ⟨hn,nm⟩).length_le_of_subset
    (show w::all.map g ⊆ all from fun x _ => complete x)
  simp only [List.length_cons,List.length_map] at more
  omega

/-- A right inverse of X inside the image of A exhausts that image whenever
it can be encoded injectively by n bits. No linearity assumption is needed
for this finite-cardinality step. -/
theorem image_identity {n : Nat} {V : Type} (A : V → V) (X : V → Cube n)
    (Xt : Cube n → V) (inv : Cube n → Cube n) (code : V → Cube n)
    (hc : ∀ u v, code (A u)=code (A v) → A u=A v)
    (hr : ∀ w, X (A (Xt (inv w))) = w) (v : V) :
    A (Xt (inv (X (A v)))) = A v := by
  let g := fun w => code (A (Xt (inv w)))
  have inject (w z : Cube n) (h : g w=g z) : w=z := by
    have eq := congrArg X (hc _ _ h)
    simpa only [hr] using eq
  obtain ⟨w, hw⟩ := cube_onto n g inject (code (A v))
  have eq := hc _ _ hw
  have hX := congrArg X eq
  rw [hr] at hX
  rwa [← hX]

def act {n m : Nat} (M : Matrix n m) (x : Cube m) : Cube n :=
  fun i => parity (finList m) (fun j => M i j && x j)
def transpose {n m : Nat} (M : Matrix n m) : Matrix m n := fun j i => M i j
def dot {n : Nat} (u v : Cube n) : Bool := parity (finList n) (fun j => u j && v j)
def unit {n : Nat} (i : Fin n) : Cube n := fun j => i==j

def mul {l n m : Nat} (A : Matrix l n) (B : Matrix n m) : Matrix l m :=
  fun i j => parity (finList n) (fun k => A i k && B k j)

theorem act_mul {l n m : Nat} (A : Matrix l n) (B : Matrix n m) (v : Cube m) :
    act A (act B v) = act (mul A B) v := by
  funext i
  unfold act mul
  calc
    _ = parity (finList n) (fun k => parity (finList m)
      (fun j => (A i k && B k j) && v j)) := by
      apply parity_congr
      intro k _
      rw [Bool.and_comm (A i k), ← parity_and]
      apply parity_congr
      intro j _
      cases A i k <;> cases B k j <;> cases v j <;> rfl
    _ = _ := by rw [parity_swap]; simp only [parity_and]

/-- Move a matrix across the binary pairing, including rectangular matrices. -/
theorem dot_act {n m : Nat} (M : Matrix n m) (w : Cube n) (v : Cube m) :
    dot w (act M v) = dot (act (transpose M) w) v := by
  unfold dot act transpose
  calc
    _ = parity (finList n) (fun i => parity (finList m) (fun j => (M i j && w i) && v j)) := by
      apply parity_congr
      intro i _
      rw [Bool.and_comm (w i), ← parity_and]
      apply parity_congr
      intro j _
      cases M i j <;> cases w i <;> cases v j <;> rfl
    _ = _ := by rw [parity_swap]; simp only [parity_and]

private theorem one {α : Type} [DecidableEq α] (xs : List α) (hn : xs.Nodup)
    (i : α) (x : α → Bool) :
    parity xs (fun j => decide (i=j) && x j) = (decide (i∈xs) && x i) := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [parity_cons, ih (List.nodup_cons.mp hn).2]
    by_cases h : i=j
    · subst j
      simp [(List.nodup_cons.mp hn).1,bxor_false]
    · simp [h,false_bxor]

private def dropIndex (p : Fin 33) (i : Fin 32) : Fin 33 :=
  if i.val<p.val then ⟨i.val,by omega⟩ else ⟨i.val+1,by omega⟩

private theorem drop_complete (p j : Fin 33) (hne : j≠p) : ∃ i, dropIndex p i=j := by
  by_cases h : j.val<p.val
  · exact ⟨⟨j.val,by omega⟩,by simp [dropIndex,h]⟩
  · have hv : j.val ≠ p.val := fun he => hne (Fin.ext he)
    have hj : p.val<j.val := by omega
    refine ⟨⟨j.val-1,by omega⟩,?_⟩
    apply Fin.ext
    simp only [dropIndex, show ¬ j.val-1<p.val by omega, if_false]
    omega

private theorem hyperplane_code (w : Cube 33) (p : Fin 33) (hw : w p=true)
    (x y : Cube 33) (hx : dot w x=false) (hy : dot w y=false)
    (h : (fun i : Fin 32 => x (dropIndex p i)) = (fun i : Fin 32 => y (dropIndex p i))) :
    x=y := by
  have away (j : Fin 33) (hj : j≠p) : x j=y j := by
    obtain ⟨i,rfl⟩ := drop_complete p j hj
    exact congrFun h i
  have hd : parity (finList 33) (fun j => bxor (w j && x j) (w j && y j))=false := by
    rw [parity_xor]
    change bxor (dot w x) (dot w y)=false
    rw [hx,hy]
    rfl
  have key := one (finList 33) (by decide) p (fun _ => bxor (x p) (y p))
  have hh : bxor (x p) (y p)=false := by
    calc
      _ = parity (finList 33) (fun j => decide (p=j) && bxor (x p) (y p)) := by simpa [mem_finList] using key.symm
      _ = _ := by
        rw [← hd]
        apply parity_congr
        intro j _
        by_cases e : j=p
        · subst j; simp [hw]
        · rw [away j e]
          simp [Ne.symm e,bxor_self]
  funext j
  by_cases e : j=p
  · subst j
    cases han : x p <;> cases hbn : y p <;> simp_all [bxor]
  · exact away j e

private theorem null_dot (M : Matrix 33 33) (w : Cube 33)
    (hz : act (transpose M) w = fun _ => false) (v : Cube 33) :
    dot w (act M v) = false := by
  rw [dot_act,hz]
  simp [dot]

/-- A nonzero left-null vector makes one coordinate of each adjacency image
recoverable from the other 32 coordinates. -/
theorem image_code (M : Matrix 33 33) (w : Cube 33) (p : Fin 33)
    (hw : w p=true) (hz : act (transpose M) w = fun _ => false) :
    ∀ x y : Cube 33, (fun i : Fin 32 => act M x (dropIndex p i)) =
      (fun i : Fin 32 => act M y (dropIndex p i)) → act M x=act M y :=
  fun x y => hyperplane_code w p hw _ _ (null_dot M w hz x) (null_dot M w hz y)

/-- A rank-32 compressed target exhausts the whole 32-dimensional
hyperplane orthogonal to the left-null witness. -/
theorem image_of_zero_dot (M : Matrix 33 33) (X : Matrix 32 33) (inv : QuadForm)
    (w : Cube 33) (pivot : Fin 33) (hw : w pivot=true)
    (hz : act (transpose M) w = fun _ => false)
    (right : ∀ v, act X (act M (act (transpose X) (applyForm inv v)))=v)
    (target : Cube 33) (ht : dot w target=false) : ∃ v, act M v=target := by
  let code := fun a : Cube 33 => fun k : Fin 32 => a (dropIndex pivot k)
  let z := fun y : LinVec => act (transpose X) (applyForm inv y)
  let g := fun y : LinVec => code (act M (z y))
  have inj (u v : LinVec) (h : g u=g v) : u=v := by
    have eq := image_code M w pivot hw hz _ _ h
    have same := congrArg (act X) eq
    exact (right u).symm.trans (same.trans (right v))
  obtain ⟨u,he⟩ := cube_onto 32 g inj (code target)
  exact ⟨z u, hyperplane_code w pivot hw _ _ (null_dot M w hz _) ht he⟩

/-- When one of 33 active vertices is a leaf with neighbour j, its pairing
in the shared 32-dimensional output can fail only if its coordinate vector
lies outside the adjacency image. A nonzero left-null vector suffices, and
the right-inverse witness supplies the other rank inequality. -/
theorem leaf_on_image (M : Matrix 33 33) (X : Matrix 32 33) (inv : QuadForm)
    (w : Cube 33) (pivot i j : Fin 33) (hw : w pivot=true)
    (hz : act (transpose M) w = fun _ => false)
    (right : ∀ v, act X (act M (act (transpose X) (applyForm inv v)))=v)
    (leaf : ∀ k, M i k = (j==k)) (lift : ∃ v, act M v=unit i) :
    pairing (fun k => X k j) (applyForm inv (fun k => X k i)) = true := by
  obtain ⟨v,hv⟩ := lift
  let code := fun a : Cube 33 => fun k : Fin 32 => a (dropIndex pivot k)
  have hi := image_identity (act M) (act X) (act (transpose X)) (applyForm inv) code
    (image_code M w pivot hw hz) right v
  rw [hv] at hi
  have col : act X (unit i) = fun k => X k i := by
    funext k
    change parity (finList 33) (fun z => X k z && (i==z)) = X k i
    have h := one (finList 33) (by decide) i (X k)
    calc
      _ = parity (finList 33) (fun j => decide (i=j) && X k j) := by
        apply parity_congr
        intro j _
        rw [Bool.beq_eq_decide_eq, Bool.and_comm]
      _ = _ := by simpa [mem_finList] using h
  rw [col] at hi
  let z := act (transpose X) (applyForm inv (fun k => X k i))
  have row : (act M z) i = z j := by
    change parity (finList 33) (fun x => M i x && z x) = z j
    have h := one (finList 33) (by decide) j z
    calc
      _ = parity (finList 33) (fun x => decide (j=x) && z x) := by
        apply parity_congr
        intro k _
        rw [leaf,Bool.beq_eq_decide_eq]
      _ = _ := by simpa [mem_finList] using h
  have hh := congrFun hi i
  change (act M z) i = _ at hh
  rw [row] at hh
  simpa [z,act,transpose,pairing,unit] using hh

/-- A failed active-leaf pairing is possible only where the unique
left-null direction is nonzero. The null-vector bit is the only per-leaf
certificate needed beyond the common compressed target and the leaf row. -/
theorem leaf_of_zero_kernel_bit (M : Matrix 33 33) (X : Matrix 32 33) (inv : QuadForm)
    (w : Cube 33) (pivot i j : Fin 33) (hw : w pivot=true)
    (hz : act (transpose M) w = fun _ => false)
    (right : ∀ v, act X (act M (act (transpose X) (applyForm inv v)))=v)
    (leaf : ∀ k, M i k = (j==k)) (bit : w i=false) :
    pairing (fun k => X k j) (applyForm inv (fun k => X k i)) = true := by
  apply leaf_on_image M X inv w pivot i j hw hz right leaf
  apply image_of_zero_dot M X inv w pivot hw hz right
  change parity (finList 33) (fun k => w k && (i==k)) = false
  calc
    _ = parity (finList 33) (fun k => decide (i=k) && w k) := by
      apply parity_congr
      intro k _
      rw [Bool.beq_eq_decide_eq, Bool.and_comm]
    _ = _ := by simpa [mem_finList,bit] using one (finList 33) (by decide) i w

/-- Specialization to the trace's invertible matrix-multiplication
character. An entrywise adjacency factorization X M Xᵀ = Ω_f supplies
the common right inverse, with no additional contraction hypotheses. -/
theorem leaf_of_character (f : Fin 16) (hf : 0<f.val) (M : Matrix 33 33)
    (X : Matrix 32 33) (w : Cube 33) (pivot i j : Fin 33)
    (hw : w pivot=true) (hz : act (transpose M) w = fun _ => false)
    (factorization : mul X (mul M (transpose X)) = omegaMat4 (f16Mat f))
    (leaf : ∀ k, M i k = (j==k)) (bit : w i=false) :
    pairing (fun k => X k j) (applyForm (invForm f) (fun k => X k i)) = true := by
  apply leaf_of_zero_kernel_bit M X (invForm f) w pivot i j hw hz _ leaf bit
  intro v
  rw [act_mul M (transpose X), act_mul X, factorization]
  change applyForm (omegaMat4 (f16Mat f)) (applyForm (invForm f) v) = v
  rw [← form_eq]
  exact apply_inverse f hf v


/-- Any encoding of all 33-bit vectors by 32 bits has a collision. -/
theorem compression_collision (g : Cube 33 → Cube 32) : ∃ a b, a≠b ∧ g a=g b := by
  apply Classical.byContradiction
  intro no
  have inj (a b) (h : g a=g b) : a=b := Classical.byContradiction (fun n => no ⟨a,b,n,h⟩)
  let left (u : Cube 32) : Cube 33 := Fin.cases false u
  let outside : Cube 33 := Fin.cases true (fun _ => false)
  obtain ⟨a,ha⟩ := cube_onto 32 (fun u => g (left u)) (fun u v h => by
    have q := inj _ _ h
    exact funext (fun i => congrFun q i.succ)) (g outside)
  have h : false=true := congrFun (inj _ _ ha) 0
  contradiction

/-- A section covering all 32-bit targets and orthogonal to w fills its hyperplane. -/
theorem section_covers (w : Cube 33) (pivot : Fin 33) (hw : w pivot=true)
    (S : Cube 32 → Cube 33) (read : Cube 33 → Cube 32)
    (right : ∀ v, read (S v)=v) (orth : ∀ v, dot w (S v)=false)
    (v : Cube 33) (hv : dot w v=false) : ∃ y, S y=v := by
  let code := fun z : Cube 33 => fun k : Fin 32 => z (dropIndex pivot k)
  have inj (a b : Cube 32) (h : code (S a)=code (S b)) : a=b := by
    have he := hyperplane_code w pivot hw _ _ (orth a) (orth b) h
    exact (right a).symm.trans ((congrArg read he).trans (right b))
  obtain ⟨y,hy⟩ := cube_onto 32 (fun j => code (S j)) inj (code v)
  exact ⟨y,hyperplane_code w pivot hw _ _ (orth y) hv hy⟩

end Matmul4x4.Proofs.SharedImageLeaf
