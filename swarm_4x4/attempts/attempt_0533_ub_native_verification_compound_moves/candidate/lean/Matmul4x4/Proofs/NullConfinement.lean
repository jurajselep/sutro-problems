import Matmul4x4.Proofs.SharedImageLeaf

namespace Matmul4x4.Proofs.NullConfinement
open Pigeonhole Algebra CharacterIntersection InverseLeaf SharedImageLeaf

private theorem coord {α : Type} [DecidableEq α] (xs : List α) (hn : xs.Nodup)
    (i : α) (v : α → Bool) :
    parity xs (fun j => decide (i=j) && v j) = (decide (i∈xs) && v i) := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [parity_cons, ih (List.nodup_cons.mp hn).2]
    by_cases h : i=j
    · subst j; simp [(List.nodup_cons.mp hn).1,bxor_false]
    · simp [h,false_bxor]

private theorem dot_unit (v : Cube 33) (j : Fin 33) : dot v (unit j)=v j := by
  unfold dot unit
  calc
    _ = parity (finList 33) (fun i => decide (j=i) && v i) := by
      apply parity_congr
      intro i _
      rw [Bool.beq_eq_decide_eq,Bool.and_comm]
    _ = _ := by simpa [mem_finList] using coord (finList 33) (by decide) j v

private theorem dot_xor (w u v : Cube 33) :
    dot w (fun i => bxor (u i) (v i)) = bxor (dot w u) (dot w v) := by
  unfold dot
  rw [← parity_xor]
  apply parity_congr
  intro i _
  cases w i <;> rfl

/-- Every left-null vector is determined by its value at any true coordinate of w. -/
theorem null_unique (M : Matrix 33 33) (X : Matrix 32 33) (inv : QuadForm)
    (w : Cube 33) (pivot : Fin 33) (hw : w pivot=true)
    (hz : act (transpose M) w=fun _ => false)
    (right : ∀ v, act X (act M (act (transpose X) (applyForm inv v)))=v)
    (z : Cube 33) (hn : act (transpose M) z=fun _ => false) :
    ∀ i, z i = (w i && z pivot) := by
  have orth (v : Cube 33) (zero : dot w v=false) : dot z v=false := by
    obtain ⟨x,hx⟩ := image_of_zero_dot M X inv w pivot hw hz right v zero
    rw [← hx,dot_act,hn]
    simp [dot]
  intro i
  cases hi : w i with
  | false => simpa only [dot_unit,Bool.false_and] using orth (unit i) (by simpa only [dot_unit] using hi)
  | true =>
    have same := orth (fun k => bxor (unit i k) (unit pivot k)) (by rw [dot_xor,dot_unit,dot_unit,hi,hw]; rfl)
    rw [dot_xor,dot_unit,dot_unit] at same
    cases hzi : z i <;> cases hzp : z pivot <;> simp_all [bxor]

/-- Restricting to a union of adjacency components preserves a left-null vector. -/
theorem restrict_null (M : Matrix 33 33) (w keep : Cube 33)
    (hz : act (transpose M) w=fun _ => false)
    (closed : ∀ i j, M i j=true → keep i=keep j) :
    act (transpose M) (fun i => w i && keep i) = fun _ => false := by
  funext j
  have row := congrFun hz j
  change parity (finList 33) (fun i => M i j && w i)=false at row
  change parity (finList 33) (fun i => M i j && (w i && keep i))=false
  calc
    _ = parity (finList 33) (fun i => (M i j && w i) && keep j) := by
      apply parity_congr
      intro i _
      cases h : M i j with
      | false => rfl
      | true => rw [closed i j h]; rfl
    _ = _ := by rw [parity_and,row]; rfl

/-- Every vertex with a true null bit belongs to every closed vertex set containing the pivot. -/
theorem confined (M : Matrix 33 33) (X : Matrix 32 33) (inv : QuadForm)
    (w keep : Cube 33) (pivot : Fin 33) (hw : w pivot=true) (hp : keep pivot=true)
    (hz : act (transpose M) w=fun _ => false)
    (right : ∀ v, act X (act M (act (transpose X) (applyForm inv v)))=v)
    (closed : ∀ i j, M i j=true → keep i=keep j) :
    ∀ i, w i=true → keep i=true := by
  intro i hi
  have h := null_unique M X inv w pivot hw hz right _ (restrict_null M w keep hz closed) i
  simpa [hi,hw,hp] using h


private theorem act_xor {n m : Nat} (A : Matrix n m) (u v : Cube m) :
    act A (fun j => bxor (u j) (v j)) = fun i => bxor (act A u i) (act A v i) := by
  funext i
  simp only [act,and_bxor_distrib_left,parity_xor]

/-- An alternating 33-vertex form with invertible 32-dimensional compression
has a nonzero null direction. Construct it from a collision of X M. -/
theorem exists_null (M : Matrix 33 33) (X : Matrix 32 33) (inv : QuadForm)
    (sym : transpose M=M) (alt : ∀ v, dot v (act M v)=false)
    (right : ∀ v, act X (act M (act (transpose X) (applyForm inv v)))=v) :
    ∃ (w : Cube 33) (pivot : Fin 33), w pivot=true ∧ act (transpose M) w=fun _ => false := by
  let F := fun v => act X (act M v)
  obtain ⟨a,b,ne,collision⟩ := compression_collision F
  let w : Cube 33 := fun i => bxor (a i) (b i)
  have fw : F w=fun _ => false := by
    change act X (act M (fun j => bxor (a j) (b j)))=_
    simp only [act_xor]
    change (fun i => bxor (F a i) (F b i))=_
    rw [collision]
    simp only [bxor_self]
  have hp : ∃ pivot, w pivot=true := by
    apply Classical.byContradiction
    intro hn
    apply ne
    funext i
    have h : w i≠true := fun h => hn ⟨i,h⟩
    change bxor (a i) (b i)≠true at h
    cases ha : a i <;> cases hb : b i <;> simp_all [bxor]
  obtain ⟨pivot,hw⟩ := hp
  let S := fun y => act M (act (transpose X) (applyForm inv y))
  have orth (y) : dot w (S y)=false := by
    change dot w (act M (act (transpose X) (applyForm inv y)))=false
    rw [dot_act,sym,dot_act]
    change dot (F w) (applyForm inv y)=false
    rw [fw]
    simp [dot]
  obtain ⟨y,hy⟩ := section_covers w pivot hw S (act X) right orth (act M w) (alt w)
  have zero := (right y).symm.trans (congrArg (act X) hy)
  change y=F w at zero
  rw [fw] at zero
  refine ⟨w,pivot,hw,?_⟩
  rw [sym,← hy,zero]
  funext i
  simp [S,act,applyForm]


private theorem symmetric_sum {α : Type} (xs : List α) (f : α → α → Bool)
    (hs : ∀ i j, f i j=f j i) (hd : ∀ i, f i i=false) :
    parity xs (fun i => parity xs (f i))=false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [parity_cons,hd,false_bxor,parity_xor,ih,bxor_false]
    have e : parity xs (f a)=parity xs (fun i => f i a) := by
      apply parity_congr
      intro i _
      exact hs a i
    rw [e,bxor_self]

/-- Over the binary field, symmetry and zero diagonal imply alternation. -/
theorem alternating {n : Nat} (M : Matrix n n) (hs : ∀ i j, M i j=M j i)
    (hd : ∀ i, M i i=false) (v : Cube n) : dot v (act M v)=false := by
  let f := fun i j => (M i j && v j) && v i
  change parity (finList n) (fun i => v i && parity (finList n) (fun j => M i j && v j))=false
  calc
    _ = parity (finList n) (fun i => parity (finList n) (f i)) := by
      apply parity_congr
      intro i _
      rw [Bool.and_comm]
      exact (parity_and _ _ _).symm
    _ = false := by
      apply symmetric_sum
      · intro i j
        simp only [f,hs i j]
        cases M j i <;> cases v i <;> cases v j <;> rfl
      · intro i; simp [f,hd]

/-- A concrete symmetric, loop-cancelled matrix with invertible compression
has exactly one nonzero left-null vector, up to the choice of its pivot. -/
theorem one_null (M : Matrix 33 33) (X : Matrix 32 33) (inv : QuadForm)
    (hs : ∀ i j, M i j=M j i) (hd : ∀ i, M i i=false)
    (right : ∀ v, act X (act M (act (transpose X) (applyForm inv v)))=v) :
    ∃ (w : Cube 33) (pivot : Fin 33), w pivot=true ∧
      (act (transpose M) w=fun _ => false) ∧
      ∀ z, (act (transpose M) z=fun _ => false) → z pivot=true → z=w := by
  obtain ⟨w,pivot,hw,hz⟩ := exists_null M X inv (funext (fun i => funext (fun j => hs j i)))
    (alternating M hs hd) right
  refine ⟨w,pivot,hw,hz,?_⟩
  intro z hn hp
  funext i
  simpa only [hp,Bool.and_true] using null_unique M X inv w pivot hw hz right z hn i

end Matmul4x4.Proofs.NullConfinement
