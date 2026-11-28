import Matmul4x4.Proofs.TaggedAdjacency
import Matmul4x4.Proofs.InversePairingCharacter

namespace Matmul4x4.Proofs.SimultaneousLeafRank
open Pigeonhole Algebra CharacterRows CharacterIntersection InversePairingCharacter
open SharedImageLeaf InverseLeaf

private def triples : List (F × F × F) :=
  (finList 16).flatMap fun f => (finList 16).flatMap fun g =>
    (finList 16).filterMap fun h =>
      if 0 < f.val ∧ f < g ∧ g < h ∧
        (inverseCode f).val ^^^ (inverseCode g).val = (inverseCode h).val
      then some (f,g,h) else none

def selects (q : F × F × F) (t : F) : Bool :=
  charBit q.1 t && charBit q.2.1 t && charBit q.2.2 t

def containsChar (q : F × F × F) (f : F) : Bool :=
  q.1 == f || q.2.1 == f || q.2.2 == f

def relevant : List (F × F × F) :=
  triples.filter fun q => (finList 16).any (selects q)

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem triple_count : relevant.length = 30 := by decide

theorem tag_degree : ∀ t : F, 0 < t.val →
    (relevant.filter fun q => selects q t).length = 4 := by decide

theorem character_degree : ∀ f : F, 0 < f.val →
    (relevant.filter fun q => containsChar q f).length = 6 := by decide

theorem joint_degree : ∀ f t : F,
    (relevant.filter fun q => containsChar q f && selects q t).length ≤ 2 := by decide

/-- The triple charge is strict when there are more directions than slots.
At equality each represented leaf must use an isolated edge, which has
no missing coordinate in a selected character. -/
theorem strict_count_budget (P D N B Z E J C S M U : Nat)
    (more : P < D)
    (degree : N+B+D=2*P) (budget : J+2*E+2*B+8*Z+S+480=4*D+8*P)
    (covered : D≤N+Z+2*M) (triple : 4*M≤6*E+2*U)
    (components : U≤2*J+C) (branch : C≤4*B+2*S)
    (isolated : D=N+Z+2*M → U=0) :
    1921 ≤ 12*D+36*P := by
  by_cases enough : 1921 ≤ 12*D+36*P
  · exact enough
  · exfalso
    have eq : D=N+Z+2*M := by omega
    have missing := isolated eq
    omega

/-- Every represented edge accounts for one leaf, with a second leaf
exactly when the edge is isolated. -/
theorem nonisolated_count {V : Type} (representatives : List V)
    (nonisolated : V → Bool) :
    (representatives.filter nonisolated).length +
      (representatives.map fun v => if nonisolated v then 1 else 2).sum =
      2 * representatives.length := by
  induction representatives with
  | nil => rfl
  | cons v rest ih =>
    cases flag : nonisolated v <;>
      simp [flag, Nat.mul_succ] <;> omega

/-- Only nonisolated representatives contribute, each in at most the number
of singular characters. The caller supplies the common list of representatives. -/
theorem missing_count_bound {V F : Type} (representatives : List V)
    (nonisolated : V → Bool) (singular : List F) (missing : V → F → Bool)
    (h : ∀ v ∈ representatives, ∀ f ∈ singular, missing v f = true →
      nonisolated v = true) :
    ((representatives.map fun v => (singular.filter (missing v)).length).sum) ≤
      singular.length * (representatives.filter nonisolated).length := by
  induction representatives with
  | nil => simp
  | cons v rest ih =>
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases flag : nonisolated v
    · have empty : singular.filter (missing v) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro f hf
        cases value : missing v f
        · decide
        · have bad := h v (by simp) f hf value
          simp [flag] at bad
      simpa [flag, empty] using tail
    · have count := List.length_filter_le (missing v) singular
      simp only [List.map_cons, List.sum_cons, List.filter_cons, flag,
        ite_true, List.length_cons, Nat.mul_succ]
      omega

/-- With at most five singular characters, only nonisolated representatives
can contribute missing coordinates. This excludes the remaining 38-slot profile
once the graph supplies that incidence bound. -/
theorem one_frequent_profile (E J C S M U : Nat)
    (budget : J+2*E+S=8)
    (covered : 20≤2*M) (triple : 4*M≤6*E+2*U)
    (components : U≤2*J+C) (branch : C≤8+2*S)
    (nonisolated : U≤5*(2*M-20)) : False := by
  omega

/-- Aggregate the triple rank and component charges, including the equality case
where every representative would have to be an isolated edge. -/
theorem count_exclusions (P D N B Z E J C S M U : Nat)
    (degree : N+B+D=2*P) (budget : J+2*E+2*B+8*Z+S+480=4*D+8*P)
    (covered : D≤N+Z+2*M) (triple : 4*M≤6*E+2*U)
    (components : U≤2*J+C) (branch : C≤4*B+2*S)
    (isolated : D=N+Z+2*M → U=0) :
    ¬ ((P=36 ∧ D=51) ∨ (P=36 ∧ D=52 ∧ 2≤B) ∨
       (P=37 ∧ D=48) ∨ (P=38 ∧ D=46)) := by
  have cut : 1920+2*B+2*E+30*Z≤12*D+36*P := by omega
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · omega
  · omega
  · omega
  · have h : 46=N+Z+2*M := by omega
    have stopped := isolated h
    omega

private def prepend {n : Nat} (b : Bool) (v : Cube n) : Cube (n+1) := Fin.cases b v

private def allCube : (n : Nat) → List (Cube n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => (allCube n).map (prepend false) ++ (allCube n).map (prepend true)

private theorem allCube_length (n : Nat) : (allCube n).length = pow2 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [allCube, List.length_append, List.length_map, ih, pow2_succ]; omega

private theorem allCube_mem (n : Nat) (v : Cube n) : v ∈ allCube n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext (fun i => Fin.elim0 i))
  | succ n ih =>
    have eq : Fin.cases (v 0) (fun i => v i.succ) = v :=
      funext (fun i => Fin.cases rfl (fun _ => rfl) i)
    rw [allCube, List.mem_append]
    have sub := ih (fun i => v i.succ)
    cases h : v 0
    · exact Or.inl (List.mem_map.mpr ⟨_,sub,h ▸ eq⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_,sub,h ▸ eq⟩)

private theorem allCube_nodup (n : Nat) : (allCube n).Nodup := by
  induction n with
  | zero => simp [allCube]
  | succ n ih =>
    have part (b : Bool) : ((allCube n).map (prepend b)).Nodup :=
      List.pairwise_map.mpr (ih.imp (fun h he =>
        h (funext (fun i => congrFun he i.succ))))
    refine List.nodup_append.mpr ⟨part false,part true,?_⟩
    intro a ha b hb
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hb
    intro he
    have eq : false=true := congrFun he 0
    contradiction

private theorem cube_le {n k : Nat} (enc : Cube n → Cube k)
    (injective : ∀ a b, enc a=enc b → a=b) : n≤k := by
  have nd : ((allCube n).map enc).Nodup := List.pairwise_map.mpr ((allCube_nodup n).imp
    (fun h he => h (injective _ _ he)))
  have le := List.Nodup.length_le_of_subset nd (show (allCube n).map enc ⊆ allCube k from
    fun x _ => allCube_mem k x)
  simp only [List.length_map, allCube_length] at le
  exact le_of_pow2_le le

private def left {n k : Nat} (v : Cube (n+k)) : Cube n := fun i => v (Fin.castAdd k i)
private def right {n k : Nat} (v : Cube (n+k)) : Cube k := fun i => v (Fin.natAdd n i)
private def join {n k : Nat} (v : Cube n) (w : Cube k) : Cube (n+k) := Fin.addCases v w

private theorem left_join {n k : Nat} (v : Cube n) (w : Cube k) : left (join v w)=v :=
  funext (fun i => @Fin.addCases_left n k (fun _ => Bool) v w i)
private theorem right_join {n k : Nat} (v : Cube n) (w : Cube k) : right (join v w)=w :=
  funext (fun i => @Fin.addCases_right n k (fun _ => Bool) v w i)

private theorem ext_parts {n k : Nat} (v w : Cube (n+k))
    (h : left v=left w) (j : right v=right w) : v=w :=
  funext (fun i => Fin.addCases (congrFun h) (congrFun j) i)

private def xor {n : Nat} (v w : Cube n) : Cube n := fun i => bxor (v i) (w i)

private theorem act_xor {n k : Nat} (A : Matrix n k) (a b : Cube k) :
    act A (xor a b) = xor (act A a) (act A b) := by
  funext i
  simp only [act, xor, and_bxor_distrib_left, parity_xor]

private theorem dot_xor {n : Nat} (v a b : Cube n) :
    dot v (xor a b) = bxor (dot v a) (dot v b) := by
  simp only [dot, xor, and_bxor_distrib_left, parity_xor]

private theorem pair_inverse_relation (f g h : F)
    (rel : (inverseCode h).val = (inverseCode f).val ^^^ (inverseCode g).val)
    (u v : LinVec) :
    pairing v (applyForm (invForm h) u) =
      bxor (pairing v (applyForm (invForm f) u)) (pairing v (applyForm (invForm g) u)) := by
  let add (a b : F) : F := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 4) a.isLt b.isLt⟩
  have check : ∀ a b c : F, charBit c (add a b) = bxor (charBit c a) (charBit c b) := by decide
  have eq : inverseCode h = add (inverseCode f) (inverseCode g) := Fin.ext rel
  simp only [pairing_as_character]
  rw [eq, check]

/-- Simultaneously code three corrections using the codes of the actual
adjacency images. The common inverse relation cancels the three target
pairings, leaving an injective code whenever the intrinsic sum separates
points of the test space. The 96 section coordinates are included in
the injection and subtracted by cardinality. -/
theorem triple_rank {n d rf rg rh : Nat} (X : Matrix 32 n)
    (f g h : F) (hf : 0<f.val) (hg : 0<g.val) (hh : 0<h.val)
    (rel : (inverseCode h).val = (inverseCode f).val ^^^ (inverseCode g).val)
    (A : F → Matrix n n) (symm : ∀ c, transpose (A c) = A c)
    (compress : ∀ c, mul X (mul (A c) (transpose X)) = omegaMat4 (f16Mat c))
    (W : Cube d → Cube n) (lift : F → Cube d → Cube n)
    (onImage : ∀ c, c ∈ [f,g,h] → ∀ x, act (A c) (lift c x)=W x)
    (cf : Cube n → Cube rf) (cg : Cube n → Cube rg) (ch : Cube n → Cube rh)
    (injf : ∀ a b, cf (act (A f) a)=cf (act (A f) b) → act (A f) a=act (A f) b)
    (injg : ∀ a b, cg (act (A g) a)=cg (act (A g) b) → act (A g) a=act (A g) b)
    (injh : ∀ a b, ch (act (A h) a)=ch (act (A h) b) → act (A h) a=act (A h) b)
    (separates : ∀ x y, (∀ z,
      bxor (dot (lift f z) (W x)) (bxor (dot (lift g z) (W x)) (dot (lift h z) (W x))) =
      bxor (dot (lift f z) (W y)) (bxor (dot (lift g z) (W y)) (dot (lift h z) (W y)))) → x=y) :
    96+d ≤ rf+rg+rh := by
  let presection (c : F) (v : Cube 32) := act (transpose X) (applyForm (invForm c) v)
  have onto (c : F) (hc : 0<c.val) (v : Cube 32) : act X (act (A c) (presection c v)) = v := by
    simp only [presection, act_mul, compress]
    change applyForm (omegaMat4 (f16Mat c)) (applyForm (invForm c) v) = v
    rw [←form_eq]
    exact apply_inverse c hc v
  let residual (c : F) (x : Cube d) := act (A c) (xor (lift c x) (presection c (act X (W x))))
  have decomp (c : F) (mem : c ∈ [f,g,h]) (x : Cube d) :
      residual c x = xor (W x) (act (A c) (presection c (act X (W x)))) := by
    simp only [residual, act_xor, onImage c mem]
  have zero_read (c : F) (hc : 0<c.val) (mem : c ∈ [f,g,h]) (x : Cube d) : act X (residual c x) = fun _ => false := by
    rw [decomp c mem, act_xor, onto c hc]
    exact funext (fun i => bxor_self (act X (W x) i))
  let enlarged (c : F) (v : Cube 32) (x : Cube d) :=
    act (A c) (xor (presection c v) (xor (lift c x) (presection c (act X (W x)))))
  have assembled (c : F) (v : Cube 32) (x : Cube d) :
      enlarged c v x = xor (act (A c) (presection c v)) (residual c x) := by
    dsimp only [enlarged]
    rw [act_xor]
  have recover (c : F) (hc : 0<c.val) (mem : c ∈ [f,g,h]) (v : Cube 32) (x : Cube d) :
      act X (enlarged c v x) = v := by
    rw [assembled, act_xor, onto c hc, zero_read c hc mem]
    exact funext (fun i => bxor_false (v i))
  have separate_one {r : Nat} (c : F) (hc : 0<c.val) (mem : c ∈ [f,g,h]) (code : Cube n → Cube r)
      (inj : ∀ a b, code (act (A c) a)=code (act (A c) b) → act (A c) a=act (A c) b)
      (v w : Cube 32) (x y : Cube d) (eq : code (enlarged c v x)=code (enlarged c w y)) :
      v=w ∧ residual c x=residual c y := by
    have same : enlarged c v x=enlarged c w y := inj _ _ eq
    have vw : v=w := by simpa only [recover c hc mem] using congrArg (act X) same
    subst w
    rw [assembled, assembled] at same
    refine ⟨rfl,funext (fun i => ?_)⟩
    have at_i := congrFun same i
    change bxor (act (A c) (presection c v) i) (residual c x i) =
      bxor (act (A c) (presection c v) i) (residual c y i) at at_i
    have cancelBit (p a b : Bool) : bxor p a=bxor p b → a=b := by
      cases p <;> cases a <;> cases b <;> decide
    exact cancelBit _ _ _ at_i
  have evaluation (c : F) (mem : c ∈ [f,g,h]) (x z : Cube d) :
      dot (lift c z) (residual c x) =
        bxor (dot (lift c z) (W x))
          (pairing (act X (W z)) (applyForm (invForm c) (act X (W x)))) := by
    rw [decomp c mem, dot_xor, dot_act (A c), symm, onImage c mem]
    unfold presection
    rw [dot_act]
    rfl
  have cancel (x z : Cube d) :
      bxor (dot (lift f z) (residual f x))
        (bxor (dot (lift g z) (residual g x)) (dot (lift h z) (residual h x))) =
      bxor (dot (lift f z) (W x)) (bxor (dot (lift g z) (W x)) (dot (lift h z) (W x))) := by
    have ef := evaluation f (by simp) x z
    have eg := evaluation g (by simp) x z
    have eh := evaluation h (by simp) x z
    simp only [ef, eg, eh, pair_inverse_relation f g h rel]
    generalize dot (lift f z) (W x) = a, dot (lift g z) (W x) = b, dot (lift h z) (W x) = c
    generalize pairing (act X (W z)) (applyForm (invForm f) (act X (W x))) = u
    generalize pairing (act X (W z)) (applyForm (invForm g) (act X (W x))) = v
    cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> rfl
  let enc (v : Cube (((32+32)+32)+d)) :=
    join (join (cf (enlarged f (left (left (left v))) (right v)))
               (cg (enlarged g (right (left (left v))) (right v))))
         (ch (enlarged h (right (left v)) (right v)))
  apply cube_le enc
  intro v w eq
  have ef := separate_one f hf (by simp) cf injf _ _ _ _ (by
    simpa only [enc, left_join] using congrArg (fun x => left (left x)) eq)
  have eg := separate_one g hg (by simp) cg injg _ _ _ _ (by
    simpa only [enc, left_join, right_join] using congrArg (fun x => right (left x)) eq)
  have eh := separate_one h hh (by simp) ch injh _ _ _ _ (by
    simpa only [enc, right_join] using congrArg right eq)
  refine ext_parts _ _ (ext_parts _ _ (ext_parts _ _ ef.1 eg.1) eh.1) (separates _ _ ?_)
  intro z
  rw [←cancel (right v) z, ←cancel (right w) z, ef.2, eg.2, eh.2]

private theorem finList_nodup (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [finList, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨j, _, hj⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero j hj
    · exact List.pairwise_map.mpr (ih.imp (fun h he => h (Fin.succ_inj.mp he)))

private theorem dot_unit {n : Nat} (u : Cube n) (i : Fin n) : dot u (unit i)=u i := by
  have key (xs : List (Fin n)) (nd : xs.Nodup) :
      parity xs (fun j => u j && (i==j)) = (decide (i∈xs) && u i) := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      rw [parity_cons, ih (List.nodup_cons.mp nd).2]
      by_cases eq : i=j
      · subst j
        simp [(List.nodup_cons.mp nd).1,bxor_false]
      · simp [Bool.beq_eq_decide_eq,eq,false_bxor]
  simpa only [dot,unit,mem_finList,decide_true,Bool.true_and] using
    key (finList n) (finList_nodup n)

/-- When a globally isolated physical edge is selected, its leaf coordinate
is in the image. The partner's unit vector maps to that coordinate. -/
theorem isolated_leaf_in_image [DecidableEq LinVec] (ks : List LinVec) (f : Fin 16)
    (pre : List Row) (r : Row) (post : List Row) (x y : LinVec)
    (hx : x ∈ ks) (hy : y ∈ ks) (hne : x ≠ y) (lit : charBit f r.tag = true)
    (orientation : (r.u=x ∧ r.v=y) ∨ (r.u=y ∧ r.v=x))
    (alone : ∀ s ∈ pre++post, charBit f s.tag=true → s.u≠y ∧ s.v≠y) :
    act (TaggedAdjacency.adjacency ks f (pre ++ r::post))
      (unit (TaggedAdjacency.index ks y hy)) = unit (TaggedAdjacency.index ks x hx) := by
  have row := TaggedAdjacency.physical_leaf_row ks f pre r post y x hy hx (Ne.symm hne) lit
    (orientation.elim Or.inr Or.inl) alone
  funext i
  change dot (TaggedAdjacency.adjacency ks f (pre ++ r::post) i)
    (unit (TaggedAdjacency.index ks y hy)) = _
  rw [dot_unit, TaggedAdjacency.symmetric]
  exact row i

private theorem dot_comm {n : Nat} (a b : Cube n) : dot a b=dot b a := by
  unfold dot
  apply parity_congr
  intro j _
  exact Bool.and_comm _ _

/-- The unit tests for a set of disjoint leaf–partner coordinates make the
sum of the three intrinsic inverse forms separate all 2m coordinates. -/
theorem leaf_tests_separate {n m : Nat}
    (f g h : F) (A : F → Matrix n n) (symm : ∀ c, transpose (A c)=A c)
    (W : Cube (m+m) → Cube n) (lift : F → Cube (m+m) → Cube n)
    (onImage : ∀ c, c ∈ [f,g,h] → ∀ x, act (A c) (lift c x)=W x)
    (leaf partner : Fin m → Fin n) (scatter : Cube m → Cube n)
    (readW : ∀ x i, W x (leaf i)=left x i)
    (readLeaf : ∀ x i, scatter x (leaf i)=x i)
    (leafTest : ∀ i, ∃ z, W z=unit (leaf i))
    (partnerTest : ∀ i, ∃ z, W z=unit (partner i))
    (edge : ∀ c ∈ [f,g,h], ∀ i, act (A c) (unit (leaf i))=unit (partner i))
    (sameLeft : ∀ c ∈ [f,g,h], ∀ x y, left x=left y →
      xor (W x) (W y)=act (A c) (scatter (xor (right x) (right y))))
    (x y : Cube (m+m))
    (eqs : ∀ z,
      bxor (dot (lift f z) (W x)) (bxor (dot (lift g z) (W x)) (dot (lift h z) (W x))) =
      bxor (dot (lift f z) (W y)) (bxor (dot (lift g z) (W y)) (dot (lift h z) (W y)))) :
    x=y := by
  have partnerEval (c : F) (mem : c∈[f,g,h]) (i : Fin m) (z v : Cube (m+m))
      (test : W z=unit (partner i)) : dot (lift c z) (W v)=left v i := by
    rw [← onImage c mem v, dot_act, symm, onImage c mem z, test,
      ← edge c mem i, ← symm c, ← dot_act, dot_comm, dot_unit, onImage c mem v, readW]
  have leq : left x=left y := by
    funext i
    obtain ⟨z,test⟩ := partnerTest i
    have e := eqs z
    simp only [partnerEval f (by simp) i z _ test, partnerEval g (by simp) i z _ test,
      partnerEval h (by simp) i z _ test, bxor_self, bxor_false] at e
    exact e
  have delta (z : Cube (m+m)) :
      bxor (dot (lift f z) (xor (W x) (W y)))
        (bxor (dot (lift g z) (xor (W x) (W y))) (dot (lift h z) (xor (W x) (W y)))) = false := by
    simp only [dot_xor]
    have eq := eqs z
    generalize dot (lift f z) (W x) = a at *
    generalize dot (lift g z) (W x) = b at *
    generalize dot (lift h z) (W x) = c at *
    generalize dot (lift f z) (W y) = d at *
    generalize dot (lift g z) (W y) = e at *
    generalize dot (lift h z) (W y) = k at *
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases k <;> simp_all [bxor]
  have leafEval (c : F) (mem : c∈[f,g,h]) (i : Fin m) (z : Cube (m+m))
      (test : W z=unit (leaf i)) :
      dot (lift c z) (xor (W x) (W y)) = bxor (right x i) (right y i) := by
    rw [sameLeft c mem x y leq, dot_act, symm, onImage c mem z, test,
      dot_comm, dot_unit, readLeaf]
    rfl
  refine ext_parts _ _ leq (funext (fun i => ?_))
  obtain ⟨z,test⟩ := leafTest i
  have e := delta z
  simp only [leafEval f (by simp) i z test, leafEval g (by simp) i z test,
    leafEval h (by simp) i z test, bxor_self, bxor_false] at e
  revert e
  cases right x i <;> cases right y i <;> decide

/-- Apply the rank bound to one exact tagged product list and operand cover. -/
theorem tagged_triple_rank [DecidableEq LinVec]
    (rs : List Row) (ks : List LinVec)
    (target : ∀ c, selected c rs = omegaMat4 (f16Mat c))
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    {d rf rg rh : Nat}
    (f g h : F) (hf : 0<f.val) (hg : 0<g.val) (hh : 0<h.val)
    (rel : (inverseCode h).val = (inverseCode f).val ^^^ (inverseCode g).val)
    (W : Cube d → Cube ks.length) (lift : F → Cube d → Cube ks.length)
    (onImage : ∀ c, c ∈ [f,g,h] → ∀ x, act (TaggedAdjacency.adjacency ks c rs) (lift c x)=W x)
    (cf : Cube ks.length → Cube rf) (cg : Cube ks.length → Cube rg) (ch : Cube ks.length → Cube rh)
    (injf : ∀ a b, cf (act (TaggedAdjacency.adjacency ks f rs) a)=cf (act (TaggedAdjacency.adjacency ks f rs) b) → act (TaggedAdjacency.adjacency ks f rs) a=act (TaggedAdjacency.adjacency ks f rs) b)
    (injg : ∀ a b, cg (act (TaggedAdjacency.adjacency ks g rs) a)=cg (act (TaggedAdjacency.adjacency ks g rs) b) → act (TaggedAdjacency.adjacency ks g rs) a=act (TaggedAdjacency.adjacency ks g rs) b)
    (injh : ∀ a b, ch (act (TaggedAdjacency.adjacency ks h rs) a)=ch (act (TaggedAdjacency.adjacency ks h rs) b) → act (TaggedAdjacency.adjacency ks h rs) a=act (TaggedAdjacency.adjacency ks h rs) b)
    (separates : ∀ x y, (∀ z,
      bxor (dot (lift f z) (W x)) (bxor (dot (lift g z) (W x)) (dot (lift h z) (W x))) =
      bxor (dot (lift f z) (W y)) (bxor (dot (lift g z) (W y)) (dot (lift h z) (W y)))) → x=y) :
    96+d ≤ rf+rg+rh := by
  apply triple_rank (TaggedAdjacency.directions ks) f g h hf hg hh rel
    (fun c => TaggedAdjacency.adjacency ks c rs) _ _ W lift onImage cf cg ch injf injg injh separates
  · intro c
    funext i j
    exact TaggedAdjacency.symmetric ks c rs j i
  · intro c
    change mul (TaggedAdjacency.directions ks)
      (mul (TaggedAdjacency.adjacency ks c rs) (transpose (TaggedAdjacency.directions ks))) = _
    rw [TaggedAdjacency.factorization rs c ks (fun r hr _ => cover r hr), target]

end Matmul4x4.Proofs.SimultaneousLeafRank
