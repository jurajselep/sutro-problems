import Matmul4x4.Proofs.StarSyndrome
import Matmul4x4.Proofs.NullConfinement
namespace Matmul4x4.Proofs.NullSyndrome
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection InverseLeaf SharedImageLeaf
abbrev xorV {n : Nat} (v w : Cube n) : Cube n := fun i => bxor (v i) (w i)
private theorem dx {n : Nat} (w u v : Cube n) :
    dot w (xorV u v) = bxor (dot w u) (dot w v) := by
  simp only [dot,xorV,and_bxor_distrib_left,parity_xor]
private theorem ax {n m : Nat} (M : Matrix n m) (u v : Cube m) :
    act M (xorV u v) = xorV (act M u) (act M v) := by
  funext i
  simp only [act,xorV,and_bxor_distrib_left,parity_xor]

private theorem one {n : Nat} (i : Fin n) (v : Cube n) (nd : (finList n).Nodup) :
    dot (unit i) v = v i := by
  have aux {α : Type} [DecidableEq α] (xs : List α) (h : xs.Nodup) (i : α) (v : α→Bool) :
      parity xs (fun j => decide (i=j) && v j) = (decide (i∈xs) && v i) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [parity_cons,ih (List.nodup_cons.mp h).2]
      by_cases e : i=a
      · subst a; simp [(List.nodup_cons.mp h).1,bxor_false]
      · simp [e,false_bxor]
  simpa [dot,unit,Bool.beq_eq_decide_eq,mem_finList] using aux (finList n) nd i v

private theorem swapdot {n : Nat} (a b : Cube n) : dot a b=dot b a := by
  apply parity_congr
  intro i _
  exact Bool.and_comm _ _

/-- The actual common direction relation z simultaneously determines every column
of the rank-one projection residual. Its scalar on v is exactly the adjacency
null syndrome dot(w,v); z is in the kernel of the physical direction map. -/
theorem rank_one (M : Matrix 33 33) (X : Matrix 32 33) (inv : QuadForm)
    (w : Cube 33) (p : Fin 33) (wp : w p=true)
    (null : act (transpose M) w=fun _ => false)
    (right : ∀ v, act X (act M (act (transpose X) (applyForm inv v)))=v) :
    ∃ z : Cube 33, act X z=(fun _ => false) ∧ dot w z=true ∧
      ∀ (v : Cube 33) (i : Fin 33),
        act M (act (transpose X) (applyForm inv (act X v))) i =
        bxor (v i) (dot w v && z i) := by
  let S := fun v => act M (act (transpose X) (applyForm inv v))
  let P := fun v => S (act X v)
  let e := unit p
  let z := xorV e (P e)
  have orth (v) : dot w (S v)=false := by rw [dot_act,null]; simp [dot]
  have hit : dot w e=true := by rw [swapdot,one p w (by decide),wp]
  have clear (v) (hv : dot w v=false) : P v=v := by
    obtain ⟨y,hy⟩ := image_of_zero_dot M X inv w p wp null right v hv
    rw [← hy]
    let drop (i : Fin 32) : Fin 33 := if i.val<p.val then ⟨i.val,by omega⟩ else ⟨i.val+1,by omega⟩
    exact image_identity (act M) (act X) (act (transpose X)) (applyForm inv) (fun a i => a (drop i)) (image_code M w p wp null) right y
  have px (a b) : P (xorV a b)=xorV (P a) (P b) := by
    change act M (act (transpose X) (act inv (act X (xorV a b)))) = _
    rw [ax,ax,ax,ax]
    rfl
  refine ⟨z,?_,?_,?_⟩
  · change act X (xorV e (S (act X e)))=_
    rw [ax,right]
    funext i
    exact bxor_self _
  · change dot w (xorV e (S (act X e)))=true
    rw [dx,hit,orth]
    rfl
  · intro v i
    change P v i=_
    cases h : dot w v with
    | false => simp [clear v h,bxor_false]
    | true =>
      have q := clear (xorV v e) (by rw [dx,h,hit]; rfl)
      rw [px] at q
      have eq := congrFun q i
      change bxor (P v i) (P e i)=bxor (v i) (e i) at eq
      change P v i=bxor (v i) (true && bxor (e i) (P e i))
      exact (by decide : ∀ a b c d : Bool, bxor a b=bxor c d → a=bxor c (true && bxor d b)) _ _ _ _ eq

theorem row_at (M : Matrix 33 33) (j i : Fin 33) (r : ∀ k, M i k=(j==k))
    (u : Cube 33) : act M u i=u j := by
  change parity _ (fun k => M i k && u k)=_
  simp only [r]
  exact one j u (by decide)

private theorem col_at (X : Matrix 32 33) (i : Fin 33) :
    act X (unit i) = fun k => X k i := by
  funext k
  change dot (X k) (unit i)=_
  rw [swapdot,one i (X k) (by decide)]

/-- Two failed degree-one rows cannot have the same unique neighbour. This is
stronger than the old condition that both lie in the same null component. -/
theorem siblings (M : Matrix 33 33) (X : Matrix 32 33) (inv : QuadForm)
    (w : Cube 33) (p : Fin 33) (wp : w p=true)
    (null : act (transpose M) w=fun _ => false)
    (right : ∀ v, act X (act M (act (transpose X) (applyForm inv v)))=v)
    (a b j : Fin 33) (ra : ∀ k, M a k=(j==k)) (rb : ∀ k, M b k=(j==k))
    (fa : pairing (fun k => X k j) (applyForm inv (fun k => X k a))=false)
    (fb : pairing (fun k => X k j) (applyForm inv (fun k => X k b))=false) : a=b := by
  obtain ⟨z,_,_,defect⟩ := rank_one M X inv w p wp null right
  have entry (k i : Fin 33) (ri : ∀ v, M i v=(j==v))
      (fk : pairing (fun q => X q j) (applyForm inv (fun q => X q k))=false) :
      bxor (k==i) (w k && z i)=false := by
    have e := defect (unit k) i
    rw [row_at M j i ri,col_at X k,swapdot w,one k w (by decide)] at e
    change pairing (fun q => X q j) (applyForm inv (fun q => X q k)) = _ at e
    exact e.symm.trans fk
  by_cases h : a=b
  · exact h
  · have aa := entry a a ra fa
    have bb := entry b b rb fb
    have ab := entry a b rb fa
    rw [show (a==a)=true by simp] at aa
    rw [show (b==b)=true by simp] at bb
    rw [show (a==b)=false by simpa using h] at ab
    exact False.elim ((by decide : ∀ a b c d : Bool, bxor true (a && b)=false → bxor true (c && d)=false → bxor false (a && d)=false → False) _ _ _ _ aa bb ab)
end Matmul4x4.Proofs.NullSyndrome
