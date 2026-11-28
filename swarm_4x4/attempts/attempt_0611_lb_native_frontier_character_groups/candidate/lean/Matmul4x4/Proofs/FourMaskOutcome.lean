import Matmul4x4.Proofs.FourMaskIndex
import Matmul4x4.Proofs.FourMaskCheck
namespace Matmul4x4.Proofs.FourMaskOutcome
open Pigeonhole PhysicalEndpointCensus FourMaskCheck FourMaskData FourMaskSound
private theorem key_bit (i j k l f : F) :
    (key i j k l).testBit f.val=decide (f∈[i,j,k,l]) := by
  simp only [key,Nat.testBit_or,Nat.testBit_two_pow,List.mem_cons,List.not_mem_nil,or_false,
    ←Fin.ext_iff]
  by_cases a : f=i <;> by_cases b : f=j <;> by_cases c : f=k <;> by_cases d : f=l <;> simp_all [eq_comm]

private theorem nonzero_bit : ∀ f : F, (65534:Nat).testBit f.val = decide (0<f.val) := by decide

private theorem as_four {α : Type} (xs : List α) (len : xs.length=4) :
    ∃ i j k l, xs=[i,j,k,l] := by
  cases xs with
  | nil => simp at len
  | cons i xs =>
    cases xs with
    | nil => simp at len
    | cons j xs =>
      cases xs with
      | nil => simp at len
      | cons k xs =>
        have one : xs.length=1 := by simpa using len
        obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp one
        exact ⟨i,j,k,l,rfl⟩

/-- Any four exceptional selectors contradict the common physical endpoint census.
The case split covers every ordered choice of four distinct nonzero selectors. -/
theorem exclude_four (p : Nat) (vs : List Vertex) (a : Admissible p vs)
    (four : (high vs).length+(near vs).length=4) : False := by
  let es := high vs ++ near vs
  have nz : (0:F)∉es := by simp [es,high,near]
  have nod : (finList 16).Nodup := by decide
  have nd : es.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nod.filter _,nod.filter _,?_⟩
    intro x hx y hy same
    obtain ⟨_,hh⟩ := List.mem_filter.mp hx
    obtain ⟨_,hn⟩ := List.mem_filter.mp hy
    have h1 : 34≤occupied vs x := (of_decide_eq_true hh).2
    have h2 : occupied vs y=33 := (of_decide_eq_true hn).2
    subst y
    omega
  let ordered := es.mergeSort (fun f g => decide (f≤g))
  have perm : ordered.Perm es := List.mergeSort_perm _ _
  obtain ⟨i,j,k,l,eq⟩ := as_four ordered (perm.length_eq.trans (by simpa [es] using four))
  have sort := List.pairwise_mergeSort (le:=fun f g : F => decide (f≤g))
    (by intro a b c ha hb; exact decide_eq_true (Fin.le_trans (of_decide_eq_true ha) (of_decide_eq_true hb)))
    (by intro a b; simp only [Bool.or_eq_true,decide_eq_true_eq]; exact Fin.le_total a b) es
  change ordered.Pairwise _ at sort
  have distinct := perm.nodup_iff.mpr nd
  have nz' : (0:F)∉ordered := fun h => nz (perm.mem_iff.mp h)
  rw [eq] at sort distinct nz'
  have ij : i≤j := of_decide_eq_true ((List.pairwise_cons.mp sort).1 j (by simp))
  have tail := (List.pairwise_cons.mp sort).2
  have jk : j≤k := of_decide_eq_true ((List.pairwise_cons.mp tail).1 k (by simp))
  have kl : k≤l := of_decide_eq_true ((List.pairwise_cons.mp (List.pairwise_cons.mp tail).2).1 l (by simp))
  simp at distinct nz'
  have strict (x y : F) (le : x≤y) (ne : x≠y) : x<y :=
    Nat.lt_of_le_of_ne le (fun h => ne (Fin.ext h))
  have recEq := registered i (strict 0 i (Nat.zero_le _) nz'.1) j (strict _ _ ij distinct.1.1)
    k (strict _ _ jk distinct.2.1.1) l (strict _ _ kl distinct.2.2)
  apply sound p vs a (atFour i j k l) _ (choose_ok _)
  intro f h
  rw [low,recEq,Nat.testBit_xor,nonzero_bit,key_bit,←eq] at h
  have mem (x : F) : decide (x∈ordered) = decide (x∈es) := by simp [perm.mem_iff]
  rw [mem] at h
  have pos : 0<f.val := by
    apply Classical.byContradiction
    intro hz
    have zero : f=0 := Fin.ext (by omega)
    subst f
    simp [nz] at h
  have off : f∉es := by
    intro yes
    simp [pos,yes] at h
  refine ⟨pos,?_⟩
  have floor := a.floor f pos
  apply Classical.byContradiction
  intro fail
  by_cases large : 34≤occupied vs f
  · apply off
    apply List.mem_append_left
    exact List.mem_filter.mpr ⟨mem_finList _,decide_eq_true ⟨pos,large⟩⟩
  · apply off
    apply List.mem_append_right
    exact List.mem_filter.mpr ⟨mem_finList _,decide_eq_true ⟨pos,by omega⟩⟩

theorem only_five (p : Nat) (vs : List Vertex) (a : Admissible p vs) :
    p=38 ∧ vs.length=46 ∧ (high vs).length=3 ∧ (near vs).length=2 := by
  have blocked := exclude_four p vs a
  have q := a.profile
  simp only [Cap448Physical.joinedProfiles,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at q
  rcases q with h|h|h|h <;> obtain ⟨hp,_,hd,_,_,hh,hn⟩ := h
  all_goals first | exact ⟨hp,hd,hh,hn⟩ | exact (blocked (by omega)).elim

/-- The final numerical exclusion only needs the single five-exception profile. -/
theorem cost_ge_449_of_last (exclude : ∀ vs : List Vertex, Admissible 38 vs →
    vs.length=46 → (high vs).length=3 → (near vs).length=2 → False)
    (program : Matmul4x4.Spec.Program) (valid : Matmul4x4.Spec.ValidMatmul4x4 program) :
    449 ≤ program.cost := by
  apply cost_ge_449_of_exclusion _ program valid
  intro p vs a
  obtain ⟨rfl,hd,hh,hn⟩ := only_five p vs a
  exact exclude vs a hd hh hn

#print axioms cost_ge_449_of_last
#print axioms only_five
end Matmul4x4.Proofs.FourMaskOutcome
