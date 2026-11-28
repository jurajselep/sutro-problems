import Matmul4x4.Proofs.FourMaskIndex
import Matmul4x4.Proofs.FourMaskCheck

section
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
end

section
namespace Matmul4x4.Proofs.FiveOccupancyParity
open Pigeonhole MatchingEndpoints PhysicalEndpointCensus FourMaskSound

def base (f : F) := if f.val=0 then 0 else 32
def hiBit (vs : List Vertex) (f : F) := decide (0<f.val ∧ 34≤occupied vs f)
def nearBit (vs : List Vertex) (f : F) := decide (0<f.val ∧ occupied vs f=33)
def req (vs : List Vertex) (f : F) := base f+b2n (hiBit vs f)+b2n (hiBit vs f)+b2n (nearBit vs f)
def cap (es : Vertex) := if es.length=1 then 8 else 12

private theorem swap_weight (vs : List Vertex) (fs : List F) :
    sumList (fun es => weight (support es) fs) vs = sumList (occupied vs) fs := by
  have weight_eq (es : Vertex) : weight (support es) fs =
      sumList (fun f => b2n (es.any (visible f))) fs := by
    simp only [weight,support_at,GlobalEndpointBudget.count_indicator]
  simp only [weight_eq]
  rw [EndpointStarBudget.swap]
  change _ = sumList (fun f => (vs.filter (fun es => es.any (visible f))).length) fs
  simp only [GlobalEndpointBudget.count_indicator]

private theorem split_two {α : Type} (es : List α) (sz : es.length=2) : ∃ a b, es=[a,b] := by
  cases es with
  | nil => simp at sz
  | cons l es =>
    have ht : es.length=1 := by simpa using sz
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp ht
    exact ⟨l,j,rfl⟩

private theorem leaf_cap : ∀ t : F, weight (vmask t) (finList 16) ≤ 8 := by decide +kernel
private theorem pair_cap : ∀ t u : F, weight (vmask t ||| vmask u) (finList 16) ≤ 12 := by decide +kernel

private theorem vertex_ceiling (es : Vertex) (h : es.length=1 ∨ es.length=2) :
    weight (support es) (finList 16) ≤ cap es := by
  rcases h with h|h
  · obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp h
    simpa [support,cap] using leaf_cap l.1
  · obtain ⟨l,j,rfl⟩ := split_two es h
    simpa [support,cap] using pair_cap l.1 j.1

private theorem sum_cap (vs : List Vertex) : sumList cap vs + 4*leaves vs=12*vs.length := by
  induction vs with
  | nil => rfl
  | cons es vs ih =>
    by_cases h : es.length=1 <;> simp [sumList,cap,leaves,h] at ih ⊢ <;> omega

private theorem exact_of_total {α : Type} (xs : List α) (lo hi : α → Nat)
    (h : ∀ x∈xs, lo x ≤ hi x) (total : sumList hi xs ≤ sumList lo xs) :
    ∀ x∈xs, hi x=lo x := by
  induction xs with
  | nil => simp
  | cons y xs ih =>
    have head := h y (by simp)
    have tail := sumList_le lo hi xs (fun x hx => h x (List.mem_cons_of_mem y hx))
    simp only [sumList_cons] at total
    intro x hx
    rcases List.mem_cons.mp hx with eq|mem
    · subst x; omega
    · exact ih (fun z hz => h z (List.mem_cons_of_mem y hz)) (by omega) x mem

private theorem req_le (vs : List Vertex) (a : Admissible 38 vs) (f : F) :
    req vs f ≤ occupied vs f := by
  by_cases z : f.val=0
  · simp [req,base,hiBit,nearBit,z,b2n]
  have pos : 0<f.val := by omega
  have floor := a.floor f pos
  by_cases h : 34≤occupied vs f <;> by_cases n : occupied vs f=33 <;>
    simp [req,base,hiBit,nearBit,z,pos,h,n,b2n] <;> omega

private theorem occupancy (vs : List Vertex) (a : Admissible 38 vs) (nv : vs.length=46)
    (nh : (high vs).length=3) (nn : (near vs).length=2) : ∀ f : F, occupied vs f = req vs f := by
  have leaf := a.leaf_count
  have capsum := sum_cap vs
  have upper := sumList_le (fun es => weight (support es) (finList 16)) cap vs
    (fun es hm => vertex_ceiling es (a.shape es hm).1)
  rw [swap_weight] at upper
  have fixed : sumList base (finList 16)=480 := by decide
  have H : sumList (fun f => b2n (hiBit vs f)) (finList 16) = (high vs).length :=
    GlobalEndpointBudget.count_indicator _ _
  have N : sumList (fun f => b2n (nearBit vs f)) (finList 16) = (near vs).length :=
    GlobalEndpointBudget.count_indicator _ _
  have total : sumList (req vs) (finList 16)=488 := by
    change sumList (fun f => base f + b2n (hiBit vs f) + b2n (hiBit vs f) + b2n (nearBit vs f)) _=_
    rw [sumList_add,sumList_add,sumList_add,fixed,H,N,nh,nn]
  exact fun f => exact_of_total (finList 16) (req vs) (occupied vs) (fun g _ => req_le vs a g)
    (by omega) f (mem_finList f)

def half (i : Fin 4) := (finList 16).filter (fun f => f.val.testBit i.val)

/-- On any bit half, the union of one or two linear tag supports has even size. -/
private theorem even_leaf : ∀ (i : Fin 4) (t : F), weight (vmask t) (half i)%2=0 := by decide +kernel
private theorem even_pair : ∀ (i : Fin 4) (t u : F), weight (vmask t ||| vmask u) (half i)%2=0 := by
  set_option maxRecDepth 16384 in decide +kernel

private theorem sum_mod {α : Type} (xs : List α) (u v : α → Nat)
    (h : ∀ x∈xs, u x%2=v x%2) : sumList u xs%2 = sumList v xs%2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hh := h x (by simp)
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem x hz))
    simp only [sumList_cons]; omega

theorem half_even (vs : List Vertex) (a : Admissible 38 vs) (i : Fin 4) :
    sumList (occupied vs) (half i)%2=0 := by
  rw [←swap_weight]
  have sm := sum_mod vs (fun es => weight (support es) (half i)) (fun _ => 0) (by
    intro es hm
    rcases (a.shape es hm).1 with h|h
    · obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp h
      simpa [support] using even_leaf i l.1
    · obtain ⟨l,j,rfl⟩ := split_two es h
      simpa [support] using even_pair i l.1 j.1)
  simpa [sumList_const] using sm

theorem odd_iff_near (vs : List Vertex) (a : Admissible 38 vs) (nv : vs.length=46)
    (nh : (high vs).length=3) (nn : (near vs).length=2) (f : F) :
    occupied vs f % 2 = b2n (nearBit vs f) % 2 := by
  rw [occupancy vs a nv nh nn f]
  unfold req
  have evenBase : base f % 2=0 := by unfold base; split <;> decide
  omega

private theorem distinguish : ∀ (f g : F), f≠g → ∃ i : Fin 4, f.val.testBit i.val ≠ g.val.testBit i.val := by decide

theorem no_five (vs : List Vertex) (a : Admissible 38 vs) (nv : vs.length=46)
    (nh : (high vs).length=3) (nn : (near vs).length=2) : False := by
  obtain ⟨f,g,h⟩ := split_two (near vs) nn
  have nod : (finList 16).Nodup := by decide
  have nd : (near vs).Nodup := nod.filter _
  rw [h] at nd
  have fg : f≠g := by simpa using nd
  obtain ⟨i,sep⟩ := distinguish f g fg
  have even := half_even vs a i
  have parity := sum_mod (half i) (occupied vs) (fun x => b2n (nearBit vs x)) (fun x _ => odd_iff_near vs a nv nh nn x)
  rw [GlobalEndpointBudget.count_indicator] at parity
  have order : (half i).filter (nearBit vs) = (near vs).filter (fun f => f.val.testBit i.val) := by
    unfold half near nearBit
    simp only [List.filter_filter]
    apply List.filter_congr
    intro x _
    exact Bool.and_comm _ _
  rw [order,h] at parity
  cases hf : f.val.testBit i.val <;> cases hg : g.val.testBit i.val <;> simp_all

#print axioms no_five
end Matmul4x4.Proofs.FiveOccupancyParity
end
