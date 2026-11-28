import Matmul4x4.Proofs.GlobalEndpointBudget

namespace Matmul4x4.Proofs.PairedCycleBudget
open Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection SharedImageLeaf TaggedAdjacency

private theorem fin_nodup (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [finList, List.nodup_cons]
    exact ⟨fun h => by
      obtain ⟨j, _, hj⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero j hj,
      List.pairwise_map.mpr (ih.imp (fun hxy he => hxy (Fin.succ_inj.mp he)))⟩

private theorem parity_unit {n : Nat} (i : Fin n) (x : Cube n) :
    parity (finList n) (fun j => x j && (i == j)) = x i := by
  have unit (xs : List (Fin n)) (nd : xs.Nodup) :
      parity xs (fun j => x j && (i == j)) = (decide (i ∈ xs) && x i) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [parity_cons, ih (List.nodup_cons.mp nd).2]
      by_cases eq : i = a
      · subst a
        simp [(List.nodup_cons.mp nd).1, bxor_false]
      · simp [beq_false_of_ne' eq, eq, false_bxor]
  simpa only [mem_finList, decide_true, Bool.true_and] using unit (finList n) (fin_nodup n)

/-- The ordered slots contributing to a physical pair, reduced modulo two. -/
def pairParity [DecidableEq LinVec] (rows : List Row) (f : Fin 16) (x y : LinVec) : Bool :=
  parity rows (fun r => charBit f r.tag && bxor (decide (r.u=y) && decide (r.v=x))
    (decide (r.v=y) && decide (r.u=x)))

/-- Opposite cycle vertices with the same selected neighbor parities give a
two-coordinate kernel vector on the actual slot adjacency. This also covers
the endpoints of a selected two-edge path and selected twin leaves. -/
theorem paired_slots [DecidableEq LinVec] (rows : List Row) (ks : List LinVec) (f : Fin 16) (nd : ks.Nodup)
    (x z : LinVec) (hx : x ∈ ks) (hz : z ∈ ks) (ne : x ≠ z)
    (same : ∀ y ∈ ks, pairParity rows f x y = pairParity rows f z y) :
    ∃ w : Cube ks.length, w (index ks x hx) = true ∧
      act (adjacency ks f rows) w = fun _ => false := by
  let a := index ks x hx
  let c := index ks z hz
  have neq : a ≠ c := by
    intro e
    apply ne
    exact (direction_index ks x hx).symm.trans
      ((congrArg (fun j => fun i => directions ks i j) e).trans (direction_index ks z hz))
  refine ⟨fun j => bxor (a == j) (c == j), by change bxor (a == a) (c == a) = true; simp [beq_false_of_ne' neq.symm, bxor_false], ?_⟩
  funext i
  simp only [act, and_bxor_distrib_left, parity_xor, parity_unit]
  have cols : adjacency ks f rows i a = adjacency ks f rows i c := by
    let y := ks.get i
    have hy : y ∈ ks := List.get_mem ..
    have idx : index ks y hy = i := Fin.ext (nd.idxOf_getElem i i.isLt)
    rw [← idx]
    exact (physical_entry ks f rows y x hy hx).trans
      ((same y hy).trans (physical_entry ks f rows y z hy hz).symm)
  rw [cols, bxor_self]


private theorem parity_perm {α : Type} (fn : α → Bool) {xs ys : List α}
    (perm : xs.Perm ys) : parity xs fn = parity ys fn := by
  induction perm with
  | nil => rfl
  | cons x _ ih => simp only [parity_cons, ih]
  | swap x y tail => simp only [parity_cons, ← bxor_assoc, bxor_comm (fn y) (fn x)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def squareRows (a b c d : LinVec) (A B C E : Fin 16) : List Row :=
  [⟨a,b,A⟩, ⟨b,c,B⟩, ⟨c,d,C⟩, ⟨d,a,E⟩]

/-- A nonempty paired selection of four actual square slots forces a
nonzero kernel on the raw active cover. Additional slots may repeat
arbitrary pairs away from the two marked corners. -/
theorem lit_square_on_active [DecidableEq LinVec] (rows other : List Row) (ks : List LinVec)
    (f : Fin 16) (nd : ks.Nodup)
    (a b c d : LinVec) (A B C E : Fin 16) (distinct : [a,b,c,d].Nodup)
    (perm : rows.Perm (squareRows a b c d A B C E ++ other))
    (offside : ∀ r ∈ other, r.u ≠ a ∧ r.v ≠ a ∧ r.u ≠ c ∧ r.v ≠ c)
    (cover : ∀ r ∈ rows, r.u ∈ ks ∧ r.v ∈ ks)
    (first : charBit f A = charBit f B) (last : charBit f C = charBit f E)
    (lit : charBit f A = true ∨ charBit f C = true) :
    let as := active rows f ks
    ∃ w : Cube as.length, w ≠ (fun _ => false) ∧
      act (adjacency as f rows) w = fun _ => false := by
  let as := active rows f ks
  have nd' : as.Nodup := by
    unfold as active
    rw [GlobalEndpointBudget.active_filter ks _ nd f]
    exact List.filter_sublist.nodup nd
  have ha : a ∈ as := by
    rcases lit with h | h
    · exact (active_cover rows f ks cover ⟨a,b,A⟩
        (perm.mem_iff.mpr (by simp [squareRows])) h).1
    · exact (active_cover rows f ks cover ⟨d,a,E⟩
        (perm.mem_iff.mpr (by simp [squareRows])) (last ▸ h)).2
  have hc : c ∈ as := by
    rcases lit with h | h
    · exact (active_cover rows f ks cover ⟨b,c,B⟩
        (perm.mem_iff.mpr (by simp [squareRows])) (first ▸ h)).2
    · exact (active_cover rows f ks cover ⟨c,d,C⟩
        (perm.mem_iff.mpr (by simp [squareRows])) h).1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at distinct
  obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd,_⟩ := distinct
  have clear (k : LinVec) (hne : ∀ r ∈ other, r.u ≠ k ∧ r.v ≠ k) (y : LinVec) :
      pairParity other f k y = false := by
    unfold pairParity
    rw [← parity_false other]
    apply parity_congr
    intro r hr
    obtain ⟨hu,hv⟩ := hne r hr
    simp [hu,hv,bxor_false]
  have ca (y : LinVec) : pairParity other f a y = false :=
    clear a (fun r h => ⟨(offside r h).1,(offside r h).2.1⟩) y
  have cc (y : LinVec) : pairParity other f c y = false :=
    clear c (fun r h => (offside r h).2.2) y
  have cols (y : LinVec) : pairParity rows f a y = pairParity rows f c y := by
    have move (k : LinVec) : pairParity rows f k y =
        pairParity (squareRows a b c d A B C E ++ other) f k y := parity_perm _ perm
    rw [move a, move c]
    simp only [squareRows,List.cons_append,List.nil_append,pairParity,parity_cons,
      ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm ad,
      Ne.symm cd,decide_true,decide_false,Bool.and_true,
      Bool.and_false,bxor_false,false_bxor]
    unfold pairParity at ca cc
    rw [ca y, cc y, first, last]
  obtain ⟨w,hw,hz⟩ := paired_slots rows as f nd' a c ha hc ac (fun y _ => cols y)
  exact ⟨w, fun e => Bool.false_ne_true ((congrFun e _).symm.trans hw), hz⟩

private def tagXor (a b : Fin 16) : Fin 16 :=
  ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem char_xor (f a b : Fin 16) :
    charBit f (tagXor a b) = bxor (charBit f a) (charBit f b) := by
  have all : (finList 16).all (fun f => (finList 16).all (fun a =>
    (finList 16).all (fun b =>
      charBit f (tagXor a b) == bxor (charBit f a) (charBit f b)))) = true := by decide
  exact beq_iff_eq.mp (forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ all f) a) b)

private def nonzeroPaired (a b : Fin 16) :=
  (finList 16).filter (fun f => f != 0 && !charBit f a && !charBit f b)

/-- Two paired-edge equations admit at least three nonzero characters. -/
theorem paired_selectors (a b c d : Fin 16) :
    3 ≤ ((finList 16).filter (fun f =>
      f != 0 && (charBit f a == charBit f b) && (charBit f c == charBit f d))).length := by
  have all : (finList 16).all (fun a => (finList 16).all (fun b =>
    decide (3 ≤ (nonzeroPaired a b).length))) = true := by decide
  have h := of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ all (tagXor a b))
    (tagXor c d))
  have eq (x y : Bool) : (!bxor x y) = (x == y) := by
    cases x <;> cases y <;> decide
  simpa only [nonzeroPaired, char_xor, eq, Bool.and_assoc] using h

/-- At full binary width, at least three nonzero selectors are dark on
all four actual square slots. This is the character count needed by
the weighted four-cycle projection-loss bound. -/
theorem dark_square_on_active [DecidableEq LinVec] (rows other : List Row) (ks : List LinVec)
    (nd : ks.Nodup) (a b c d : LinVec) (A B C E : Fin 16) (distinct : [a,b,c,d].Nodup)
    (perm : rows.Perm (squareRows a b c d A B C E ++ other))
    (offside : ∀ r ∈ other, r.u ≠ a ∧ r.v ≠ a ∧ r.u ≠ c ∧ r.v ≠ c)
    (cover : ∀ r ∈ rows, r.u ∈ ks ∧ r.v ∈ ks)
    (full : ∀ f : Fin 16, f ≠ 0 → let as := active rows f ks
      ∀ w : Cube as.length, act (adjacency as f rows) w = (fun _ => false) →
        w = fun _ => false) :
    3 ≤ ((finList 16).filter (fun f => f != 0 &&
      !charBit f A && !charBit f B && !charBit f C && !charBit f E)).length := by
  have eq : (finList 16).filter (fun f => f != 0 &&
      (charBit f A == charBit f B) && (charBit f C == charBit f E)) =
      (finList 16).filter (fun f => f != 0 &&
        !charBit f A && !charBit f B && !charBit f C && !charBit f E) := by
    apply List.filter_congr
    intro f _
    by_cases hz : f = 0
    · subst f
      rfl
    by_cases first : charBit f A = charBit f B
    · by_cases last : charBit f C = charBit f E
      · have dark : ¬ (charBit f A = true ∨ charBit f C = true) := by
          intro lit
          obtain ⟨w,hn,hk⟩ := lit_square_on_active rows other ks f nd a b c d A B C E
            distinct perm offside cover first last lit
          exact hn (full f hz w hk)
        cases hA : charBit f A <;> cases hC : charBit f C <;> simp_all
      · cases hC : charBit f C <;> cases hE : charBit f E <;> simp_all
    · cases hA : charBit f A <;> cases hB : charBit f B <;> simp_all
  rw [← eq]
  exact paired_selectors A B C E

/-- A paired selector is dark on all four edges or gives a two-edge path
or full square. At weighted defect two, a dark selector loses two
projected dimensions. The other selectors spend binary nullity. -/
theorem square_budget (defect loss nullity dark lit : Nat)
    (hd : defect ≤ 2) (paired : 3 ≤ dark + lit)
    (projection : defect = 2 → 2 * dark ≤ loss)
    (kernel : lit ≤ nullity) :
    30 * defect ≤ 36 + 4 * loss + 8 * nullity := by
  by_cases he : defect = 2
  · have := projection he
    omega
  · omega

/-- Minimum number of edges consumed by arms of the specified parities,
allowing just one odd arm to have length one. Also valid for cross chains. -/
def chainEdges (count odd : Nat) : Nat :=
  2 * (count - odd) + (3 * odd - if odd = 0 then 0 else 2)

def hubRank (o0 o1 cross oddCross : Nat) : Nat :=
  if (o0 > 0 ∧ o1 > 0) ∨ (oddCross < cross ∧ (o0 > 0 ∨ o1 > 0)) then 4
  else if o0 > 0 ∨ o1 > 0 ∨ oddCross < cross ∨ oddCross = 1 then 2
  else 0

private def hubTest (l0 l1 cross o0 o1 x q0 q1 : Nat) : Bool :=
  let a0 := 4 - (2 * l0 + cross)
  let a1 := 4 - (2 * l1 + cross)
  let e := chainEdges a0 o0 + chainEdges a1 o1 + chainEdges cross x +
    (4 * (l0 + l1) - (q0 + q1))
  let s := 2 + o0 + o1 + (cross - x) + (l0 - q0) + (l1 - q1)
  decide (30 * (s - hubRank o0 o1 cross x) + 18 ≤ 9 * (e + l0 + l1 + cross) + 30)

private def through (n : Nat) := List.range (n + 1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem hub_table :
    (through 2).all (fun l0 => (through 2).all (fun l1 =>
      (through (4 - 2 * max l0 l1)).all (fun cross =>
        (through (4 - (2*l0 + cross))).all (fun o0 =>
          (through (4 - (2*l1 + cross))).all (fun o1 =>
            (through cross).all (fun x =>
              (through l0).all (fun q0 => (through l1).all (fun q1 =>
                hubTest l0 l1 cross o0 o1 x q0 q1)))))))) = true := by decide

private theorem through_mem {i n : Nat} (h : i ≤ n) : i ∈ through n :=
  List.mem_range.mpr (Nat.lt_succ_of_le h)

/-- Check the two-hub surcharge from the exact chain counts and rank lower
bound. The weighted pivot and chain extraction supply the last three inputs. -/
theorem hub_budget (l0 l1 cross o0 o1 x q0 q1 e v defect : Nat)
    (h0 : 2*l0 + cross ≤ 4) (h1 : 2*l1 + cross ≤ 4)
    (ho0 : o0 ≤ 4 - (2*l0 + cross)) (ho1 : o1 ≤ 4 - (2*l1 + cross))
    (hx : x ≤ cross) (hq0 : q0 ≤ l0) (hq1 : q1 ≤ l1)
    (edges : chainEdges (4 - (2*l0 + cross)) o0 +
      chainEdges (4 - (2*l1 + cross)) o1 + chainEdges cross x +
      (4*(l0+l1) - (q0+q1)) ≤ e)
    (vertices : v + l0 + l1 + cross = e + 2)
    (nullity : defect ≤ 2+o0+o1+(cross-x)+(l0-q0)+(l1-q1)-hubRank o0 o1 cross x) :
    30*defect + 9*v ≤ 18*e + 30 := by
  have hcross : cross ≤ 4 - 2 * max l0 l1 := by omega
  have t := List.all_eq_true.mp hub_table l0 (through_mem (show l0 ≤ 2 by omega))
  have t := List.all_eq_true.mp t l1 (through_mem (show l1 ≤ 2 by omega))
  have t := List.all_eq_true.mp t cross (through_mem hcross)
  have t := List.all_eq_true.mp t o0 (through_mem ho0)
  have t := List.all_eq_true.mp t o1 (through_mem ho1)
  have t := List.all_eq_true.mp t x (through_mem hx)
  have t := List.all_eq_true.mp t q0 (through_mem hq0)
  have t := List.all_eq_true.mp t q1 (through_mem hq1)
  have certified := of_decide_eq_true t
  change 30 * (2+o0+o1+(cross-x)+(l0-q0)+(l1-q1)-hubRank o0 o1 cross x) + 18 ≤
    9 * (chainEdges (4 - (2*l0 + cross)) o0 +
      chainEdges (4 - (2*l1 + cross)) o1 + chainEdges cross x +
      (4*(l0+l1) - (q0+q1)) + l0+l1+cross) + 30 at certified
  omega

/-- The scalar replay sums the clean path and cycle inequalities with the
single budget for the union of the two hub components. -/
structure ComponentBudget where
  edges : Nat
  vertices : Nat
  defect : Nat
  loss : Nat

theorem cap_40_44_components (hub : ComponentBudget) (clean : List ComponentBudget)
    (localBound : ∀ c ∈ clean, 30*c.defect + 9*c.vertices ≤ 18*c.edges + 4*c.loss)
    (hubBound : 30*hub.defect + 9*hub.vertices ≤ 18*hub.edges + 30)
    (edgeCount : hub.edges + sumList ComponentBudget.edges clean = 40)
    (vertexCount : hub.vertices + sumList ComponentBudget.vertices clean = 44)
    (projection : 360 + 4*(hub.loss + sumList ComponentBudget.loss clean) ≤
      30*(hub.defect + sumList ComponentBudget.defect clean)) : False := by
  have sumBound : 30 * sumList ComponentBudget.defect clean +
      9 * sumList ComponentBudget.vertices clean ≤ 18 * sumList ComponentBudget.edges clean +
      4 * sumList ComponentBudget.loss clean := by
    clear projection edgeCount vertexCount
    induction clean with
    | nil => decide
    | cons c rest ih =>
      have first := localBound c (List.Mem.head _)
      have tail := ih (fun x hx => localBound x (List.Mem.tail _ hx))
      simp only [sumList_cons]
      omega
  omega

end Matmul4x4.Proofs.PairedCycleBudget
